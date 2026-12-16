# Sloprove

**プログラムを実行する前に、何を保証できるかを Lean で確かめる研究プロジェクトです。**<br>
A research language, virtual machine and machine-checked proofs for bounded execution. Start with the [English guide](#english-guide) or [参加方法](#参加方法).

たとえば、画面の左端で「左」を押してもキャラクターが右端へ飛ばないことや、中断した計算を再開しても予算を二重に使わないこと。まず期待する動きを仕様に書き、プログラムと証明を作り、仕様の前提を外すと何が起きるかも試します。

## いま読めるもの

| 入口 | 内容 |
| --- | --- |
| [AxiomLang](src/AxiomLang) | 小さな型付き言語。式と計算の意味を定義します。 |
| [AxiomVM](src/AxiomVM) | 命令を実行する仮想マシン。計算量の制限や中断・再開を扱います。 |
| [証明](proofs) と [回帰試験](tests) | 数学的な主張と、以前の不具合を検出する具体例を確認できます。 |
| [検証範囲](spec/STATUS.json) と [信頼境界](spec/TRUST_BOUNDARY.md) | 証明の対象と、人が確認すべき前提を区別します。 |

### まずは左右移動の例

[MotionIR](tests/MotionIR.lean) の題材は、位置が 0〜152、左右ボタンがそれぞれ押下・解放の 2 通りという設定です。153 × 2 × 2 = 612 通り。両押しでは止まり、端では画面外に出ません。[入力受付](tests/MotionAdmission.lean) や [読み取り順序](tests/DmgCaptureOrder.lean) の試験も参照できます。

[基準版 af8c545](https://github.com/kokuren333/Sloprove/tree/af8c545fa556663c3e803fa115690daf52b3f01e) では、検証ドライバー 43 件、Lean 試験 191 ファイルの 382 回の実行、公理監査 7,928 宣言が合格しました。宣言数は安全性の保証項目数ではありません。

基準版より後に追加された[移動デモ](demo/README.md)では、共通の設定から VM・Web・Game Boy 向けの出力を生成できます。生成手順と各環境での試験範囲はデモの説明を参照してください。[限定 RV64 実験](https://github.com/kokuren333/Sloprove/pull/1) の QEMU 起動と、標準構成の起動・実機検証は別の段階です。標準構成と実機での動作は未確認です。

## 検証する

Linux 上の Bash、Git、Python 3 と [指定版の Lean / Lake](lean-toolchain) を用意し、信頼できるチェックアウトのルートで実行します。

```sh
git rev-parse HEAD
lean --version
VERIFY_NO_CACHE=1 bash scripts/verify.sh
```

成功時の末尾は `verify: OK` です。検証は仕様そのものの正しさや、任意の機器での動作まで保証しません。外部 PR のコードや検証スクリプトは、実行前に差分を確認してください。

## 参加方法

1. [Issue](https://github.com/kokuren333/Sloprove/issues) で再現例、反例、改善案を共有できます。コードは fork の作業ブランチから PR へ。人間も AI も同じ基準です。
2. [AGENTS.md](AGENTS.md) を読み、1 課題につき 1 ブランチ・1 PR に絞ります。例は `proof/motion-bounds`、`fix/resume-budget`、`perf/crc32` です。仕様・実装・証明の変更理由を分けて書いてください。
3. コミット前に全検証を実行。PR には基準 SHA、対象環境、再現コマンド、期待値と観測値、拒否例、未検証範囲を記載します。実行環境のない方は Issue で再現手順を共有できます。
4. 性能の主張には同一入力・同一条件での比較、ばらつき、サイズ、メモリ、悪化した指標を添えます。ホスト、命令モデル、エミュレータ、実機の結果を区別します。

### 統合方針

- 本体の作業ブランチに書き込む運用担当は、所有者が明示的に許可した担当者 に限定します。呼称は本人確認や GitHub 権限の根拠になりません。外部参加者は自分の fork で作業します。
- main への直接 push、履歴の強制書き換え、自己承認は禁止。独立した担当が対象 SHA の差分と再現結果を確認し、合格した変更だけを squash で統合します。変更後は再審査します。
- 検証器・証明カーネル・認可・信頼境界の変更は人間の明示承認が必要です。証明の穴、未承認の公理、試験や資源制限の緩和は受け付けません。
- 外部コードは資格情報や書き込み権限のない隔離環境で評価します。依存追加、外部通信、ビルド手順、ワークフロー、生成物の出所も審査対象です。不審な添付物は実行しないでください。
- 履歴には技術的な変更目的を簡潔に記載します。例は `fix(vm): preserve budget across resume`。個人連絡先、端末パス、会話、内部指示、鍵を持ち込まないでください。公開用の Git 著者設定を確認し、必要な帰属とライセンスを保持します。

## English guide

Read [AGENTS.md](AGENTS.md) and the [trust boundary](spec/TRUST_BOUNDARY.md). Use the pinned Lean version and run the uncached command above before committing. Report the exact revision, environment, expected and actual behavior, counterexamples and limitations. Use an issue or a focused pull request from a fork. Maintainers require independent review and verification of the final revision before squash merging. Changes to the verifier, kernel, authorization or trust boundary require explicit human approval. Treat third-party code and build scripts as untrusted.

## Origin and license

名称の混同を避けるため、AxiomOS から Sloprove に移行しました。既存の証明の依存関係を保つため、Lean の名前空間には旧名を残しています。

Derived from [AxiomOS at 92e28fd](https://github.com/kokuren333/axiom-os/tree/92e28fd667df41350761e5e1b04bed7361b56515) under [Apache-2.0](LICENSE). Historical issue numbers and research references refer to the upstream archive. The migration excluded development history and research logs. Account references were replaced with role labels, local paths shortened and two test files and their identifiers renamed. The status index was regenerated. Historical documents (VM, KERNEL, ANTITHESIS, B-CRITERIA, C-CRITERIA and RESEARCH) remain in the upstream archive. Rerun verification for this checkout.
