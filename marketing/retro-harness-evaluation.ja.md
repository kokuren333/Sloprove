# Godot と GBA で同じ攻略手順を残せるか

**2026-12-15　第一製品は条件付き GO。** 自作の一画面パズルを両版で調整し、解説やお手本の手順を維持したい作者一人の試作に絞る。単発の移植、物理や音楽との同期が中心の作品、配布ファイルしかない案件は対象外。公開サービスへの投資は保留する。

**一文ピッチ（製品仮説）**　自作パズルの盤面を Godot と GBA で往復編集し、両方が狙った版で動き、同じ手で同じマスに着くか確かめる。

## 最初の試験　両方とも古い盤面なら、比較は通ってしまう

**まずは下を1回押し足す。** [Product 固定版の例](https://github.com/kokuren333/Sloprove/blob/89cf19249bc07bd30595954ead896ae5d778f0ba/product/retro/README.md)では、左上の0から右を3回押すと、マス3が床なら3、壁なら2で止まる。マス番号は上から数えた行 × 8 ＋ 左から数えた列で、どちらも0始まり。各ボタンは毎回離す。右を R、下を D、左を L、上を U と書く。

マス3を開く→閉じる→開くと、停止位置は **3→2→3**。最初と最後が同じ盤面 A なら、最初の A を再利用しても盤面全体と操作結果が一致する。そこで元の A→B→A は復元の確認に残し、別試行の最後だけマス3の真下の11も開けた C にする。

| 版 | マス3・11の順（`.` 床、`#` 壁） | 右・右・右 | 続けて下 | 理由 |
|---|---|---|---:|---|
| A | `.#` | 1 → 2 → 3 | **3** | 11 が壁 |
| B（公開例の初期盤面） | `##` | 1 → 2 → 2 | **10** | 2 の真下は床 |
| C | `..` | 1 → 2 → 3 | **11** | 11 も床 |

### 1　手元で比較する / Run the offline control

このガイドと[検査用スクリプト](crossing-reload.py)を含む版のリポジトリ直下で実行する。Python 3.10 以上の標準ライブラリーだけを使う。調査時の marketing 基準 `13ecdaf240f544a181acbc720fdacfaffa7f2136` は旧ガイドを含むが、この試験は含まない。Godot や GBA、ゲームファイルを使わず、[公開盤面](https://github.com/kokuren333/Sloprove/blob/89cf19249bc07bd30595954ead896ae5d778f0ba/product/retro/board.py)のうちこの入力で関係する7マスだけを模型にした。

```sh
python3 -I -B marketing/crossing-reload.py
```

結果10行の最後に `ABC RRRD | 3 10 11 | 5 / 0` と出れば成功。各環境が1回目は1版、2回目は2版、3回目は3版のどれかを使うと仮定する。両環境で6×6通りから全て最新版の1通りを除く。右3回の後に足す方向を変え、**位置の履歴だけ**で古い版の使用を見逃す組み合わせを数えた。

| 試行 | 両者の一致だけで見逃す | 各版の期待位置と比べて見逃す |
|---|---:|---:|
| A→B→A、右3回のみ、または上下左右いずれかを1回追加 | 9/35 | 3/35 |
| A→B→C、右3回のみ、または左・右・上のどれかを1回追加 | 9/35 | 3/35 |
| A→B→C、下を1回追加 | 5/35 | 0/35 |

最後の5通りは両方が同じ古い履歴をたどる場合。これは用意した取り違えの全数で、障害の発生率ではない。C と表示されても衝突判定だけが A のままなら、右3回までは正しく見え、下を押した時に初めて差が出る。逆に B で第3手を落としても壁に当たった場合と位置が同じになる。入力を受け取った証拠は別に要る。

### 2　6行の観測値を検査する / Check six observations

次は**手作りの正例**。実測値ではない。左から試行順、環境、読み戻したマス3・11、初期位置、右・右・右・下の押下後と解放後の位置を順に並べる。標準入力は ASCII 512 バイト以内、下の順に6行、各行12項目。ROM、PCK、識別情報は渡さない。

```sh
python3 -I -B marketing/crossing-reload.py --check ABC <<'ROWS'
1 godot .# 0 1 1 2 2 3 3 3 3
1 gba .# 0 1 1 2 2 3 3 3 3
2 godot ## 0 1 1 2 2 2 2 10 10
2 gba ## 0 1 1 2 2 2 2 10 10
3 godot .. 0 1 1 2 2 3 3 11 11
3 gba .. 0 1 1 2 2 3 3 11 11
ROWS
```

成功時は `ABC | six rows match | runtime origin unverified`、終了0。最後の2行とも末尾を `3 3` に変えると、両者が一致していても `3 godot move 4 press expected cell 11` で終了1。復元試験は `--check ABA` にして3回目のマスと位置を1回目と同じにする。2マスと位置の一致だけでは、他のマス、読み直した時刻、記録の出所は分からない。

### 3　実行環境で試す条件（未実施）

1. 自作・利用許諾済みの専用盤面で、A→B→A と A→B→C を別々に作る。各段階で PCK と GBA の両方を予定した編集用 JSON と個別に `compare` し、両方の `same_board` を要求する。無編集の往復はバイト一致も調べる。
2. [Godot 4.3](https://docs.godotengine.org/en/4.3/classes/class_projectsettings.html#class-projectsettings-method-load-resource-pack) の `load_resource_pack()` は既定で同じパスを置き換える。[FileAccess.get_file_as_bytes()](https://docs.godotengine.org/en/4.3/classes/class_fileaccess.html#class-fileaccess-method-get-file-as-bytes) で `res://board.json` を開き直し、空なら中止。ホストが移動判定に使う盤面も照合する。[既に読み込んだクラスの更新に関する開発者の質問](https://forum.godotengine.org/t/load-resource-pack-doesnt-overwrite-class/102812)は読み込み順を調べる動機になる。JSON でも同じ障害が起きたという証拠ではない。
3. [mGBA の Lua API](https://mgba.io/docs/scripting.html) では GBA の ROM 先頭が `0x08000000`。固定版のマス領域はオフセット `0x302` からなので、`read8()` で `0x08000305` と `0x0800030D` を読み、0 を床、1 を壁として記録する。`setKeys()` と `runFrame()` だけでは1手の完了は分からない。[この版のプログラム](https://github.com/kokuren333/Sloprove/blob/89cf19249bc07bd30595954ead896ae5d778f0ba/product/retro/crossing.py)では現在位置が `r9` にあり、壁でも解放待ちに戻る。押した後は解放待ち、離した後は次の押下待ちに入ったことを確認してから `readRegister("r9")` で読む案を試す。観測できない欄は推測で埋めず保留する。
4. まず各版を新規起動し、再読込に対応したら同じセッションでも試す。各試行で6行の一致と、C の判定だけ A に戻した負例の検出を継続条件にする。同じ検査を共通 JSON 方式にも使い、二度目の編集で確認の手間が減るかを比べる。

## 最短手数も表示経路も変わらないのに、解説が使えなくなる

空の 8×8 盤面で左上の 0 から右下隣の 9 へ進む。右を R、下を D とする。探索が選ぶのは RD、作者が解説に使うのは DR と仮定する。

| 一つだけ置く壁 | 最短手数 | 探索が選ぶ経路 | 解説の DR |
|---|---:|---|---|
| 1（右隣） | 2 | DR に変わる | 成立 |
| 8（真下） | 2 | RD のまま | **第1手で壁** |
| 63（右下端） | 2 | RD のまま | 成立 |

**手順を保存する理由は、作者が別解を選べることにある。** 探索結果が変わったら警告する方式だと、上の1件目で不要な警告が出て、2件目を見逃す。作者が特定の解き方を残す必要がなければ、この機能の優先度は低い。

## 公開版で分かること

別ブランチの [Product ガイド](https://github.com/kokuren333/Sloprove/blob/89cf19249bc07bd30595954ead896ae5d778f0ba/product/retro/README.md) と [試験記録](https://github.com/kokuren333/Sloprove/blob/89cf19249bc07bd30595954ead896ae5d778f0ba/product/EVIDENCE.md) を `89cf19249bc07bd30595954ead896ae5d778f0ba` で確認した。対象は Crossing v1 専用 GBA（1,024 バイト）と Godot 4.3.0 用の専用データ PCK（形式 2、352 バイト）。PCK の中身は `res://board.json` 一つ。JSON は編集用の中間表現で、遊ぶには盤面を読む Godot 側のゲームが別途必要だ。

- `compare` の終了 0 は両入力の受理を示す。盤面の一致は `same_board`、端点移動は `changed_endpoints`、壁の位置は `changed_cells` を読む。`move_delta` が 0 でも経路が変わる。[探索](https://github.com/kokuren333/Sloprove/blob/89cf19249bc07bd30595954ead896ae5d778f0ba/product/retro/board.py) は左・右・上・下の順で同じ長さの経路から一本を選ぶ。
- ガイドの例は 0 から 63 への盤面で、マス 3 を開くと選ばれる経路が変わり、どちらも14手。旧経路は 3 を通らず、開いた後も成立する。逆に壁を戻すと新経路は第3手で止まる。次の例では、公開された二つの方向列と変更位置からこの差だけを確かめる。
- この版の `previous_route` は編集前に探索が選んだ経路を編集後に再検査する。3を閉じる例では `valid: false`、`completed_moves: 2`、最初の失敗は右の第3手。端点移動時は `valid: null` になる。任意の入力列や解放は扱わない。固定版は手元にないため、製品コマンドの結果は公開記録に基づく。

## 別解を試す / Test a saved solution

調査時の marketing 基準 `7e399e2408aca140ea5a4890672684209e2c2425` はこのガイドを含まない。初版は `13ecdaf`。以下をシェルにまとめて貼り付ける。Python 3.10 以上の標準ライブラリーだけを使う。ファイル入出力なし。固定の右・下移動だけを調べる合成試験で、ROM や PCK は読まない。

```sh
python3 -I -B - <<'PY'
from itertools import combinations

def steps(route):
    row = col = 0
    for key in route:
        assert key in "RD"
        row += key == "D"
        col += key == "R"
        assert row < 8 and col < 8
        yield 8 * row + col

def blocked(route, wall):
    return next((i for i, cell in enumerate(steps(route), 1) if cell == wall), None)

old, new = "RRDDRRDDRRDDDR", "RRRRDDDDRRDDDR"
assert all(len(path) == 14 and list(steps(path))[-1] == 63 for path in (old, new))
assert blocked(old, 3) is None and blocked(new, 3) == 3
print("cell 3 | old avoids it | new enters on move", blocked(new, 3))

for n in (1, 7):
    # The two corners can be joined in 2*n moves using only R and D.
    # Earlier R positions come first, matching the documented tie break.
    routes = []
    for right in combinations(range(2 * n), n):
        path = "".join("R" if i in right else "D" for i in range(2 * n))
        routes.append((path, set(steps(path))))
    first, saved = "R" * n + "D" * n, "D" * n + "R" * n
    assert routes[0][0] == first
    changed, broken = set(), set()
    for wall in range(1, 64):
        if wall == 9 * n:
            continue
        best = next(path for path, cells in routes if wall not in cells)
        if n == 1 and wall in (1, 8, 63):
            print("wall", wall, "| selected", best, "| RD", blocked("RD", wall),
                  "| DR", blocked("DR", wall))
        if best != first:
            changed.add(wall)
        if blocked(saved, wall) is not None:
            broken.add(wall)
    assert changed == set(steps(first)) - {9 * n}
    assert broken == set(steps(saved)) - {9 * n}
    assert changed.isdisjoint(broken)
    print("goal", 9 * n, "| moves", 2 * n, "| changed only", len(changed),
          "| broken only", len(broken), "| neither", 62 - len(changed | broken))
PY
```

```text
cell 3 | old avoids it | new enters on move 3
wall 1 | selected DR | RD 1 | DR None
wall 8 | selected RD | RD None | DR 1
wall 63 | selected RD | RD None | DR None
goal 9 | moves 2 | changed only 1 | broken only 1 | neither 60
goal 63 | moves 14 | changed only 13 | broken only 13 | neither 36
```

RD・DR 欄の数字は最初に壁に当たる手番号、`None` は壁を通らないことを表す。下2行は始点と終点を除く62か所を一つずつ壁にした結果。どちらの終点でも右を先に使い切る経路と下を先に使い切る経路の途中のマスは重ならない。壁一つなら一方は必ず残り、最短手数は変わらない。したがって最短経路では左や上を使う必要がなく、最大でも右7手の位置を14手から選ぶ3,432通りで足りる。

終点63では、探索の経路だけが変わる13件と作者の経路だけが壊れる13件が完全に分かれた。これは意図的に外周を通る二経路を選んだ結果で、実際の編集での発生率ではない。全列挙はこの実験の比較用に限り、製品には指定された一本の検査を提案する。今回の試験、製品の変換処理、実行環境、性能、需要に Lean による保証はない。

## 既存の手段でどこまで足りるか

[Godot の開発者の質問と実装例](https://forum.godotengine.org/t/how-to-record-and-replay-game-events-demo-files/20626)では、デモ再現のため物理フレームごとの入力を記録している。[JSoko](https://jsokoapplet.sourceforge.io/help/level-menu.html) は開始時に全解答を、移動後に現在の履歴を盤面とともに書き出せる。入力の保存には実例がある。GBA との往復を求める作者数は分からない。

**最も強い反証**　共通 JSON と既存の Godot テスト、mGBA でも今回の6行は作れる可能性がある。端点が固定で元の手順が正しければ、解説経路の確認も既存の `changed_cells` と通過マスの照合で足りる。両形式の読み戻しと再試験の手間を減らせなければ専用製品の根拠は弱い。

[Godot 4.3 の AStarGrid2D](https://docs.godotengine.org/en/4.3/classes/class_astargrid2d.html) では盤面サイズ変更後に `update()`、次に壁を設定し、斜め移動を禁止して経路を調べられる。[NetworkX](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.shortest_paths.generic.all_shortest_paths.html) なら同距離の解も列挙できる。Sloprove に残る価値仮説は、両形式から読み直した盤面で同じ入力を検査し、再編集の手間を減らすことだ。

| 作者の仕事 | 公開されている手順と限界 | 採否への影響 |
|---|---|---|
| Godot から同じ題材を GBA へ移す | [Shiny Gen の開発元による実例](https://shinygen.ai/blog/can-godot-make-gba-games)では同サービス内で別の GBA 作品を書き起こし、絵を描き直した。最初の版でステージや音が省かれた。 | 一度作り直すだけなら先例がある。省略・代替の一覧を作者と決め、残すルールだけ照合する。 |
| 一から作り、Web でも遊ぶ | [Shimmer Engine](https://holocatt.itch.io/shimmerengine) はブロックでイベントを作り、Build ROM とプレイヤー付き Build HTML を提供。開発元は初期アルファで実機未試験と明記。 | GBA と Web の二出力だけでは選ぶ理由が弱い。 |
| 直接実装し、入力を再現する | [Butano](https://github.com/GValiente/butano) で C++ と devkitARM または Wonderful Toolchain を使う。[mGBA の Lua API](https://mgba.io/docs/scripting.html) はキー指定、フレーム送り、メモリー読み出しができる。 | 記録の再生も既存手段で組める。手動版にも同じテストを許す。 |
| 元の制作環境を取り戻す | [GDRE Tools](https://github.com/GDRETools/gdsdecomp) の `--recover` は PCK 等からプロジェクト復元を試みる。 | 復元の成否から GBA の判定一致は分からない。元プロジェクトを保持する。 |

上表は公開説明の比較で、外部ツールは未実行。[Godot の JSON 欠落報告](https://forum.godotengine.org/t/exported-project-crashes-error-file-must-be-opened-before-use/12066)や [GBA の Web 埋め込みに関する質問](https://gvaliente.itch.io/butano-fighter)も個別の工程に関するものだ。

## 次の実験　作者一人、盤面一つ、編集二回

**未実施。** 対象は元の Godot プロジェクトを持ち、両版の編集を自分で選んだ作者。利用権を確認した自作素材だけをローカルで使う。ROM のエミュレーションは既存プログラムの実行、今回の往復は仕様内の盤面データの変換。任意のゲームの自動移植やソース復元は扱わない。

1. 作者が元作品から8×8の静止した迷路を切り出す。四方向に一マスずつ動き、到達で終了する。可動障害物や物理、音楽同期、セーブを外すと遊びが成立しないなら中止する。元のゲームで解説用の方向列と各手の位置を記録し、盤面とは別に保持する。入力は最初の試作では1〜63手に限る。
2. Godot から盤面だけを取り出し、Product の `pack` で専用 PCK を作って `import` で GBA に変換する。逆方向は `export` で GBA から専用 PCK を作る。無編集の往復では元のバイト列を要求する。[Godot 4.3 のパック読み込み](https://docs.godotengine.org/en/4.3/tutorials/export/exporting_pcks.html)では同名リソースを既定で置き換える。各版を専用ホストの新しいセッションで起動し、読み込んだ盤面を確認する。未知のパックは開かない。
3. 上の2手の例で、空盤面から PCK 側で 1 を塞ぎ、次に GBA から戻した盤面で 1 を開けて 8 を塞ぐ。両版で DR の成功、続いて第1手で停止することを要求する。次に作者自身の盤面でも「残す変更」と「壊す変更」を一つずつ試す。端点を動かしたら元の手順との比較は保留する。
4. mGBA で方向ごとに押下と解放を行い、実際の位置と到達を Godot と比較する。壁に当たる手で位置が進まないことも確認する。固定のローカルブラウザー再生はその後に別途試す。対象 GBA は BIOS ロゴ検査を省く直接起動を前提とする。通常起動、実機、ブラウザーでの動作は未確認。

**中止基準**　無編集で1バイトでも変わる、同一版の盤面・各手の位置・成否・最初に進めない手のいずれかが一つでも食い違う、操作や再挑戦ができない場合は技術検証を止める。

**採用仮説**　共通表を使う Butano 実装と mGBA の自動試験を対照にし、同じ作者が同じ変更を別々の初期状態から試す。初期構築と各編集について、両版の再試験合格までの分数と手修正回数だけを手元で比較する。待ち時間と修正を含め、順序を逆にして再試行する。作者が逆方向の編集や特定手順の維持を必要としない場合、または二度目の編集時間が一度でも対照以上なら第一製品としての投資を止める。累計時間も両順序で短くなるまで対象を広げない。記録不足は保留する。

## 他の4レーンへの優先提案

1. **Product**　新形式より先に、専用 PCK を読む最小の Godot ホストで移動判定に使うマス3・11と押下・解放後の位置を出力する。上の3版で右3回と下1回を試し、C で判定だけが A の場合に第4手の不一致を出せることを受入条件にする。
2. **Research**　まず仕様内の66バイトの盤面レコードの往復と、同一盤面からの四方向1手の位置・壁判定の保存を証明対象として依頼する。ファイル全体や実行環境は含めない。
3. **Web/ROM Lab**　GBA 直接起動の可否を確認し、ローカル固定プレイヤーで押下・解放ごとの位置と再挑戦を記録する。GB/GBC の試験とは分ける。
4. **CyberSprite**　自作の8×8タイル一枚を透明色込み16枠で描き直し、向きと色を確かめる。盤面変換とは独立に測る。

## 公開は別判断

[SLOPCADE](https://arcade.slophilia.com/) の4秒・8秒枠を企画上の前提とし、盤面の手数から秒数は推定しない。実際に操作と再挑戦が枠に収まる場合に限り、4秒の挑戦を切り出す。8秒は単独の遊びとして試せてから検討する。長編は途中で切らず別カタログ候補として保留する。サイト仕様や受入 API は未確認。

将来の投稿案は作者の個別同意と権利・内容審査を必須とする。受け取るのは版付きルール、制限付き入力列、固定長のタイル・パレットだけ。合計16 KiB 以下、入力は最大480回とする案で、余分な項目は拒否。PCK、ROM、任意の JS・HTML・Wasm は受け取らない。固定プレイヤーはアカウントと別オリジンで認証情報・外部通信から隔離し、通報、作者による撤回、審査側の停止を用意する。今回は送信、投稿、公開、連絡を行っていない。

## English summary

**Conditional go for one local puzzle trial.** From the checkout containing this guide run `python3 -I -B marketing/crossing-reload.py` with Python 3.10+. Reopening cell 3 recreates the first board, so even a full board comparison cannot show it was reloaded. In a separate run, also open cell 11 on the third build. Press and release Right three times, then Down. Expect **3, 10, 11** across builds. Comparing the two hosts to each other missed five of 35 synthetic stale histories. Comparing each to its expected positions missed none in this model. The six-row example checks supplied observations only.

Product’s separate Crossing v1 supports one GBA template and a Godot 4.3 data pack. A playable Godot host is still needed. Stop if reverse edits or saved solutions are unnecessary, the versions disagree, or the second edit fails to beat shared JSON in either trial order. No Product CLI, engine, browser, hardware or user trial ran here. No Lean guarantee extends to these checks, performance or demand.

## 付録　回避ゲームの先行試験　勝敗が同じでも入力を落としている

以前の回避ルールの試験を残す。Python 3.10 以上の標準ライブラリーを使い、外部入力もファイル出力もない。

<details>
<summary>回避ルールの再現用コマンドを表示</summary>

```sh
python3 -I -B - <<'PY'
"""Offline sensitivity experiment with synthetic rule data, no game files."""

import json


TICKS = 240
CONTACT = 120
BEFORE = b'{"v":1,"speed":2,"lo":16,"hi":22}'
AFTER = b'{"v":1,"speed":3,"lo":16,"hi":22}'
HELD = {"idle": "." * TICKS, "left": "L" * TICKS, "right": "R" * TICKS}
PROBES = {
    f"R{count}": "." * (CONTACT - count) + "R" * (TICKS - CONTACT + count)
    for count in (2, 3)
}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def encode(raw):
    """Accept exactly the two canonical records in this experiment."""
    if raw not in (BEFORE, AFTER):
        raise ValueError("missing or unsupported challenge rules")
    data = json.loads(raw)
    return bytes(data[key] for key in ("v", "speed", "lo", "hi"))


def decode(table):
    if table not in (bytes([1, 2, 16, 22]), bytes([1, 3, 16, 22])):
        raise ValueError("unsupported rule table")
    fields = dict(zip(("v", "speed", "lo", "hi"), table, strict=True))
    return json.dumps(fields, separators=(",", ":")).encode("ascii")


def reference(raw, inputs):
    """Direct expectation from cumulative displacement for one-way traces."""
    data = json.loads(raw)
    danger = range(data["lo"], data["hi"])
    lost = False
    rows = []
    for tick in range(1, TICKS + 1):
        net = inputs.count("R", 0, tick) - inputs.count("L", 0, tick)
        x = max(0, min(31, 16 + net * data["speed"]))
        if tick == CONTACT:
            lost = x in danger
        rows.append((tick, x, lost))
    return rows


def replay(table, inputs, fault=None):
    """Step the test model, optionally injecting one deliberate difference."""
    _, speed, lo, hi = table
    x, lost = 16, False
    rows = []
    for tick, key in enumerate(inputs, 1):
        old = x
        if key == "L" and not (fault == "drop_left" and tick == 1):
            x = max(0, x - speed)
        if key == "R":
            x = min(31, x + speed)
        if tick == CONTACT:
            pos = old if fault == "early" else x
            lower = pos > lo if fault == "open_low" else pos >= lo
            upper = pos <= hi if fault == "closed_high" else pos < hi
            lost = lower and upper
        rows.append((tick, x, lost))
    return rows


def first_difference(expected, actual):
    if len(expected) != TICKS or len(actual) != TICKS:
        raise ValueError("incomplete replay")
    for tick, (a, b) in enumerate(zip(expected, actual, strict=True), 1):
        if a != b:
            return tick
    return None


def check_controls(raw, name, inputs):
    require(len(inputs) == TICKS and set(inputs) <= set(".LR")
            and not ("L" in inputs and "R" in inputs), name)
    expected = reference(raw, inputs)
    table = encode(raw)
    require(first_difference(expected, replay(table, inputs)) is None, name)
    final, full = set(), set()
    for fault in ("open_low", "closed_high", "early", "drop_left"):
        actual = replay(table, inputs, fault)
        if actual[-1] != expected[-1]:
            final.add(fault)
        first = first_difference(expected, actual)
        if first is not None:
            require(first == (1 if fault == "drop_left" else CONTACT), fault)
            full.add(fault)
    return final, full


def expect_refusal(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError(f"{function.__name__} accepted invalid fixture")


def check_refusals(rows):
    for invalid in (None, BEFORE[:-1], BEFORE.replace(b"2,", b"2.0,"),
                    BEFORE.replace(b"1,", b'1,"v":1,'), BEFORE.replace(b"16", b"15")):
        expect_refusal(encode, invalid)
    for invalid in (b"", bytes([2, 2, 16, 22]), bytes([1, 2, 16, 22, 0])):
        expect_refusal(decode, invalid)
    for invalid in ([], rows[:-1], rows + rows[:1]):
        expect_refusal(first_difference, rows, invalid)


def main():
    original = encode(BEFORE)
    require(decode(original) == BEFORE, "original readback")
    edited = original[:1] + b"\x03" + original[2:]
    require(decode(edited) == AFTER and encode(AFTER) == edited, "edit readback")
    print("synthetic only | speed 2 -> 3 | JSON and four-byte table agree")
    for raw, probe in ((BEFORE, "R3"), (AFTER, "R2")):
        final, full, extra = set(), set(), {}
        for name, inputs in (HELD | PROBES).items():
            end_hits, trace_hits = check_controls(raw, name, inputs)
            edge = {"closed_high", "early"} if name == probe else set()
            want = {"open_low"} if name == "idle" else edge
            require(end_hits == want, f"terminal state {name}")
            require(trace_hits == ({"drop_left"} if name == "left" else want), name)
            if name in HELD:
                final.update(end_hits)
                full.update(trace_hits)
            else:
                extra[name] = trace_hits
            if name == probe:
                require(reference(raw, inputs)[CONTACT - 1] == (120, 22, False), name)
        print(f"speed {encode(raw)[1]} | held final {len(final)}/4 | held replay {len(full)}/4"
              f" | add R2 {len(full | extra['R2'])}/4 | add R3 {len(full | extra['R3'])}/4")

    right = PROBES["R2"]
    current = reference(AFTER, right)
    stale = replay(original, right)
    first = first_difference(current, stale)
    require(first == 119 and current[119] == (120, 22, False)
            and stale[119] == (120, 20, True), "stale rules")
    print(f"stale R2 | first difference {first} | tick 120 edited 22 safe, stale 20 lost")
    check_refusals(current)


if __name__ == "__main__":
    main()
PY
```

</details>

```text
synthetic only | speed 2 -> 3 | JSON and four-byte table agree
speed 2 | held final 1/4 | held replay 2/4 | add R2 2/4 | add R3 4/4
speed 3 | held final 1/4 | held replay 2/4 | add R2 4/4 | add R3 2/4
stale R2 | first difference 119 | tick 120 edited 22 safe, stale 20 lost
```

合成ルールは `{"v":1,"speed":2,"lo":16,"hi":22}` と speed を 3 にした版の二つだけ。順に各1バイトの表へ変換し、表の2バイト目を編集して JSON に戻す。これは将来の GBA 内データ領域の模型。PCK や ROM は開かない。

初期位置16、範囲0〜31。各ステップで左右に移動して範囲内に収める。120回目の移動直後に一度だけ `16 ≤ x < 22` なら失敗し、以降も動きながら結果を保持する。240回目で終了。片方向の入力累計から求めた位置と、表を使って逐次移動した位置を、ステップ番号・失敗フラグとともに照合した。

| 意図的に入れた変更 | 何で分かったか |
|---|---|
| 下端16を安全とする | 無操作の最終状態だけで検出。 |
| 最初の左入力を落とす | 左押しで1回目から位置が違う。最後には両者とも左端で成功する。 |
| 上端22も失敗とする | 120回目に22へ着く入力で検出。 |
| 移動前に判定する | 同じ入力で直前の危険域を参照し、失敗に変わる。 |

無操作・左押し・右押しの3本では、全状態を比べても上端と判定順の誤りを見逃した。R2 は119回目、R3 は118回目から右を押し続ける。出力の各 add 列は元の3本にその1本だけを追加した結果。移動量2では R3、3では R2 がちょうど22に届く。**追加の入力を R3 に固定すると、編集後の検出数は4件から2件に落ちる。** 両方の記録を保存する。

R2 の勝敗が編集で変わるのは意図どおり。編集後の片側だけに旧表が残った場合、119回目で位置が19対18、120回目で22対20となる。合否は同じ版どうしで決め、版をまたぐ差は変更が反映された証拠として別に表示する。上の4件を検出しても、原因の一意な特定や未知の入力での一致は保証できない。
