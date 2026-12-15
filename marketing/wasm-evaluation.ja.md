# Wasm の定数畳み込みを評価する

**同じ 34 バイトの Wasm が、ある条件では採用され、別の条件では差し戻される。**
どちらも妥当で、関数 `f()` は 0 を返す。違うのは変換候補に割り当てた VM の命令予算（fuel）だけだ。

対象は、Wasm コンパイラの整数最適化パスを保守し、変換前後の回帰テストを書く開発者だ。ここでは Sloprove の研究用実装で、戻り値の一致だけでは検出できない予算のずれを切り分ける。

## 最初の実行

評価日 2026-12-15。実装の基準は Sloprove の `784b88f62677aefb2ccca823452aebaaa178a780`。
[評価スクリプト](wasm-evaluation.sh)とガイドを初めて含む版は `9df6d4303316b04d4129bfb34c39ff949fd2d12b`。こちらのリポジトリ直下で実行する。
確認環境は Bash 5.3.9、Lean 4.36.0（[指定版](../lean-toolchain)）、Node.js v26.13.1、sed、grep。すべて導入済みとする。ネットワークや事前の Lake ビルドは不要。

```bash
bash marketing/wasm-evaluation.sh
```

終了コード 0 で、次の 6 行が見えれば成功。まず `fold` と `extra` の行を見比べる。

```text
case bytes valid f fuel spare decision selectedFuel
reference 40 true 0 8 3 keep 8
fold 34 true 0 4 3 accept 4
extra 34 true 0 5 4 keep 8
pair 37 true 0 6 3 keep 8
padded 35 true 0 4 - keep 8
truncated 33 false - 4 - keep 8
```

`valid` は Node.js の `WebAssembly.validate`、`f` は実行した戻り値。
`fuel` は入力予算、`spare` は Sloprove の VM モデルで実行後に残る予算。
`selectedFuel` は採用した候補、または維持した原本に付ける**実行前**の予算。
`-` は未実行またはモデルで判定できない値を表す。

<details>
<summary>評価スクリプトを含まない固定版だけで採否を再現する</summary>

上記の SHA には後から追加した `marketing/` がない。次のブロックを Bash にまとめて貼り付けると、既存の[テスト用データ](../tests/RecompileWasmSelect.lean)から中心の 2 件だけを Lean で実行できる。Node.js の妥当性検査は含まない。

```bash
(
  set -o pipefail
  {
    for m in AxiomLang/{Core,Surface} AxiomVM/{VM,Encoding} \
        AxiomLang/Recompile{Prefix,Sweep,Admission,Wasm,WasmWide,WasmSelect}; do
      echo section
      sed '/^import /d' "src/$m.lean" || exit 1
      echo
      echo end
    done
    echo 'open Recompile Recompile.Wasm Recompile.Wasm.Wide'
    grep -E '^private def (policy|zeroRef|zero) :' tests/RecompileWasmSelect.lean || exit 1
    echo '#eval [4, 5].map fun fuel => (fuel, accepts policy zeroRef (zero.1, fuel))'
  } | lean -DwarningAsError=true --stdin
)
```

既存の公理依存表示の後、末尾が `[(4, true), (5, false)]` で終了コード 0 なら成功。

</details>

どちらの手順も固定版の実装を依存順にメモリ上で連結し、各ファイルの import を省いて `lean --stdin` に渡す。テストからは名前で指定した定義だけを使う。ソースやビルド成果物は書き換えない。失敗したら、まず実行位置、指定版の Lean、テストの定義名と書式を確認する。通常のモジュールビルドや証明の再検査は行わない。

## なぜ予算を増やすと差し戻されるのか

原本は `(1 + (-1)) + 0`。定数を積む命令が 3 回、加算が 2 回で、予算 8 から 5 を引くと **3** 残る。定数 0 に畳み込むと命令は 1 回。予算 4 なら残りは **3**、予算 5 なら **4** になる。後者では変換前より 1 命令分多く使えてしまう。

[判定実装](../src/AxiomLang/RecompileWasmSelect.lean)の `Wide.accepts` は、原本と候補をそれぞれバイト列と予算の組として受け取る。両方が[資源検査](../src/AxiomLang/RecompileAdmission.lean)に通り、戻り値と残り予算がともに一致する必要がある。今回はスタック上限 3、途中値の絶対値上限 8192、置換許可あり、各ステップは観測しない設定。残り予算は比較する。

| ケース | 判定を分けた条件 |
|---|---|
| reference | 原本自身との比較。サイズが減らないので維持する。 |
| fold / extra | バイト列は同一。残り予算が原本と一致する fold だけを採用する。 |
| pair | `0 + 0` は残り予算も一致し、40 バイトから 37 バイトに縮む。候補の上限 36 バイトを超える。 |
| padded | 定数 0 を `80 00` と符号化した。これは [Wasm の整数表現](https://www.w3.org/TR/wasm-core-1/#integers)で許されるが、[読み取り処理](../src/AxiomLang/RecompileWasm.lean)は最短表現で再出力したバイト列との一致を求める。 |
| truncated | 末尾の end を欠く。妥当性検査で失敗し、Node.js では実行しない。 |

`keep` の場合、`Wide.select` は元のバイト列と予算を両方維持する。原本の実行許可を与える操作ではない。回帰テストでは、候補のバイト列を固定して fuel だけを変え、差し戻し時の予算も検査するとよい。

## どの工程で使うか

[Binaryen のテスト手順](https://github.com/WebAssembly/binaryen/blob/main/README.md)には、変換結果の検査とランダムなパスの試験がある。こうした作業が対象選定の根拠であり、Sloprove の利用実績や需要は未確認。

| 工程と公開ツール | 確認できること | この例で残る問い |
|---|---|---|
| [wasm-tools](https://github.com/bytecodealliance/wasm-tools/blob/main/README.md) の `validate` | 機能セットを選び、個々のファイルが妥当か検査する。 | 同じファイルに付けた 2 通りの VM 予算は、この検査の入力に含まれない。 |
| [Wasmtime](https://docs.wasmtime.dev/cli-options.html) の `run` と `--invoke` | モジュールをインスタンス化して指定のエクスポートを呼び出せる。 | 今回は両方 0 を返す。[Wasmtime 独自の fuel](https://docs.wasmtime.dev/api/wasmtime/struct.Store.html#method.set_fuel)には消費量 0 の演算もあり、ここで数える VM 命令との対応は仮定できない。 |
| [Binaryen](https://github.com/WebAssembly/binaryen/wiki/Fuzzing) の `wasm-opt` と `wasm-reduce` | `-ttf` で生成し、`--fuzz-exec` で最適化前後の結果を観測する。失敗時は終了コードと標準出力を保つように例を縮小できる。 | 戻り値だけを比較すると予算の差が見えない。縮小時にも保持したい条件を検査側で定義する必要がある。 |

上の比較は公開資料に基づく。この実験で実行するのは Lean と Node.js で、各ツールの CLI は使わない。

**使いどころ**は、自作の定数畳み込みのレビューで、同じ値を返す候補に対する予算、サイズ、符号化の境界例を設計するとき。対象は決まった形の引数なし関数 `f : () → i32` と、定数・加算だけの[限定された文法](../spec/RecompileWasmWide.md)に限る。

**対象外**は、一般の Wasm ファイルの受入検査、メモリや外部呼び出し、分岐を含む変換、実機での速度や消費メモリの評価。[Lean の定理](../proofs/AxiomProofs/RecompileWasmSelect.lean)の `accepts_spec` と `select_preserves` が扱うのはこのモデル内の条件と選択結果である。シェル、Node.js、外部エンジン、稼働中のシステムへの保証はない。

## 採用を判断する実験

仮説は、整数最適化の回帰テストに残り予算の比較を加えると、戻り値比較が見逃す予算のずれを検出できること。次に独立した固定環境で、原本と候補のバイト列を保ったまま候補の予算だけを 4 から 5 に変える。両方で妥当かつ戻り値 0、判定は採用から維持に変化し、維持時に原本の予算 8 が戻ることを採用条件とする。どれかが崩れたら、この回帰テストの導入を見送る。さらに、既存のテスト環境で実装やガイドを編集せずにこの検査を追加できるかを試す。手直しが必要なら、現状の手順で導入できるという仮説は棄却する。今回の 6 行は手元での観測に限る。

## English summary

For maintainers of Wasm integer optimization passes, this experiment isolates a regression that return-value tests miss. The same valid 34-byte module returns zero with either proposed budget. Sloprove's research selector accepts fuel 4 because both computations leave three VM steps. Fuel 5 leaves four, so the selector keeps the original 40 bytes and fuel 8. The script exercises fixed local fixtures and Node.js validation. The model covers a restricted class of closed sums. General Wasm equivalence, runtime performance and adoption remain untested.
