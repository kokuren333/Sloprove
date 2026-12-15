# ROM Lab で自作 GB デモの命令置換を見分ける

**「入力の照合件数」が増えても、ゲーム中の置換は 0 回かもしれない。**
自作 Game Boy デモの Web 版を配布前に点検する開発者向けに、候補の抽出、実際の呼び出し、出力の一致を順に切り分ける。

2026-12-15。手元で試したのは下の合成 JSON と音声比較の対照実験。
[ROM Lab の研究版](https://github.com/kokuren333/Sloprove/tree/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab)
は別ブランチの公開ソースを読んだ。HTML の生成、Firefox での再生、実機との比較は未実施。

## 1　ROM なしで候補を調べる / Check candidates without a ROM

このガイドと [検査スクリプト](rom-lab-ir.py) がある marketing 版のリポジトリ直下で実行する。
Run from the root of the marketing checkout containing this guide. Use Python 3 with the standard library only. The example is synthetic.

```bash
python3 -B marketing/rom-lab-ir.py <<'JSON'
[{"key":255,"op":0,"k":255,"plan":"i"},
 {"key":256,"op":1,"k":0,"plan":"i"},
 {"key":257,"op":1,"k":1,"plan":"d"}]
JSON
```

```text
{"candidates": 3, "byte_cases": 768, "simplifiable_keys": [255, 256], "runtime_hits": null}
```

| key | 演算 | 256 入力を照合した結果 |
|---|---|---|
| 255 | AND 255 | 常に入力と同じ。モデルの H フラグは立つ。 |
| 256 | XOR 0 | 常に入力と同じ。モデルの H フラグは消える。 |
| 257 | XOR 1 | 最下位ビットが反転する。入力をそのまま返す案は使えない。 |

最後の `"d"` だけを `"i"` にすると終了 1、`invalid IR: key 257 expected plan d`。
最初の 2 件は同じ値を返しても H が異なる。命令ごとに元のフラグ処理が必要だ。
このスクリプトは演算結果から簡約方法を分類する。フラグ、Wasm 本体、候補の網羅性は検査しない。

[画面](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/page.html) の
「IR .json」で得た自分の `logic.json` も同じスクリプトの標準入力に渡せる。
上限は UTF-8 で 65,536 バイト、配列 0〜768 件。各要素は上記 4 項目のみ。
`op` は AND・XOR・OR の順に 0・1・2、`k` は 0〜255、`key = 256 × op + k` は重複不可。
`plan` は通常演算 d、入力そのまま i、定数 0 の z、定数 255 の f。

**English.** Feed the sample or your own local IR export to stdin. The filter checks up to 768 distinct entries in 65,536 UTF-8 bytes. It classifies each operation over all 256 byte inputs. Change the last plan to `i` to see a refusal. Both identity cases preserve the byte but have different modeled half-carry flags. The filter checks byte plans only. A null hit count means execution is unknown.

## 2　静的 HTML で切り替える / Compare off and on

以下は **未追試の手順**。手元に信頼できる固定版のビルドがある場合に使う。
[README](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/README.md)
と [ビルド手順](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/build.sh)
は Lean、Emscripten、Python 3、Git と binjgb の指定版を前提にする。
[パッカー](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/pack.py)
はデモを HTML に埋め込み、別途 GB ファイルも作る。どちらもこの評価では共有しない。
自作または利用許諾を確認した素材だけを使い、同梱の [binjgb ライセンス表示](https://github.com/binji/binjgb/blob/666cb0c8cd52b9a34fcea8f4b3ff00f26dcba447/LICENSE) を保つ。

1. 新規 Firefox プロファイルで外部通信を遮断し、ネットワーク記録を開始してから `index.html` を直接開く。まず同梱デモで試す。ページ由来の外部リクエストは失敗した試行も数える。
2. 「生成した Wasm を使う」を外し、**リセット**。画面が動いてから一時停止し、下表の 4 項目を控える。起動直後は既定で有効。途中で外すだけでは前の回数が残る。
3. チェックを入れて**再びリセット**。同じデモを無操作で動かし、一時停止して比較する。ブラウザを終了し、新規プロファイルでもう一度試す。

| 表示 / Display | 無効 / Off | 有効 / On |
|---|---|---|
| 抽出候補の種類 | N | 同じ N |
| 入力の照合件数 | 256 × N | 256 × N |
| 生成コードの実行回数 (hits) | 0 | 置換が起きれば正 |
| うち簡約済み (reduced) | 0 | 0 以上 hits 以下。簡約の実行を示すには正の値が必要 |

[候補抽出](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/compiler.js)
はデータを含む隣接バイトを調べる。無効でも生成と照合は走る。
[実行時の分岐](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/bridge.c)
で生成関数を呼んだ時だけ hits が増える。無効時も同じ改変版 binjgb を使う。手動停止ではフレーム数が揃わないので、回数の完全一致や出力一致は判定しない。

**English · pending browser trial.** Use the trusted pinned build and its bundled demo locally. Keep the license notice and the embedded cartridge private for this test. Block external traffic, record attempts and open the file in a fresh Firefox profile. Uncheck 生成した Wasm を使う, press リセット, wait for motion and pause with 一時停止. Record the four counters above. Enable, reset and repeat. Restart in another fresh profile. Both runs prepare candidates. Only dispatch increments hits. Manual timing cannot establish output parity.

## 3　出力一致の判定 / Test the same input

別版の [Firefox テスト](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/test.py)
は Playwright で同じデモのヘッダーを GB と両対応の 2 設定にし、設定ごとに無効・有効の Worker を比較する。
各 240 ステップの入力は無操作 15、右 85、下 80、左 60。
毎回の画素・出力音声バイトを比較し、無効時の hits が 0、有効時の最終 reduced が正であることなどを要求する。
各設定の表示名、hits、reduced を記録する。別の GBC 専用作品を試した結果にはならない。

**盲点**　音声が両方とも毎回空なら長さと内容は一致する。合成した 240 組で空同士は一致し、1 組だけ `[1,2]` と `[2,1]` にすると不一致になった。
実際のテストは音声の総バイト数や外部通信を報告しない。非空を確認できなければ音声は「未確認」とする。
[GB Studio の左右反転報告](https://github.com/chrismaltby/gb-studio/issues/2265) が示すように、再生経路の検査も別に必要だ。ROM Lab で同じ症状を観測したわけではない。

**採用仮説**　公開手順だけで同梱デモの置換と出力一致を 2 回確認できる。各設定で無効時 0、有効時に簡約あり、全 240 組一致、音声出力あり、外部要求 0 を条件とする。手順変更が必要、条件違反、記録不足のいずれでも現状の導入を見送る。現行テストの標準出力だけでは判定に必要な情報が足りない。

**English.** For exact replay, use the linked Firefox test on the separate revision. Compare off/on workers per header with 15 idle, 85 right, 80 down and 60 left steps. Require identical pixels and audio throughout, nonempty audio over the run, zero baseline hits, positive reductions and no external requests on both trials. The current report omits audio volume in bytes and network attempts. Empty arrays can compare equal. Treat missing measurements as inconclusive.

## 適用範囲 / Scope

[ヘッダー検査](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/romlab/compiler.js)
の対象は 32 KiB〜8 MiB の 2 の累乗サイズ、指定のカートリッジ種別、RAM コードとチェックサムの条件を満たす GB/GBC。受付は動作保証にならない。起動用 ROM や永続セーブを必要とする試験には向かない。
[Lean のモデル](https://github.com/kokuren333/Sloprove/blob/6cc7777180bd9be89ea75fa2b19d620fee0ad8fb/tests/RomLabLogic.lean)
の `choose_correct` と `same_observation` は即値 AND・XOR・OR の 8 ビット結果とモデル上のフラグを扱う。読み取り後の PC と経過 tick は同じ値を与えている。

**English.** This is a research experiment for selected GB/GBC headers and power-of-two sizes from 32 KiB to 8 MiB. Only the immediate logic model has the stated Lean results, given identical post-fetch PC and ticks. The shell, Python, JS, C integration, generated Wasm, browser, whole games, performance and demand are outside that claim. See the [workflow comparison and test record](EVIDENCE.md).
