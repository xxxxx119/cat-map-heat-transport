# 再現手順 — 公開版

> **固定版の照合：** 元のpublic-v1のmanifestを検査する場合は、後続のmainブランチではなく、[Zenodoの固定版](https://doi.org/10.5281/zenodo.24657701) または [334ファイルの固定コミット](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6) を使用する。過去のmanifestとSHA-256一覧は変更しない。後日追加した引用・案内情報により、`CITATION.cff`、`README_JP.md`、`PUBLICATION.md`、`REPRODUCE.md` は元の固定版と異なる。元の数学原稿・Leanファイルは変更していない。

[英語原文](REPRODUCE.md)

この版はプロジェクトのソースと継承した検証証拠を保全する。元の完全ソースビルド用アーカイブには、外部パッケージZIP、生成済みProofWidgets資産、大容量のraw checker export、内部実行ログが含まれていた。これらは公開版では再配布しない。**独立した全再ビルドには固定依存と生成資産の取得が必要であり、この公開版については実行していない。**

## 1. 公開ファイルを検査・照合する

公開アーカイブのルート（またはGitHubのチェックアウト先）でPython 3.11以降を使用する。次のコードは `PUBLICATION_MANIFEST.json` の全項目を照合するものであり、数学的真偽を検査するものではない。

~~~python
from pathlib import Path
from hashlib import sha256
import json
root = Path.cwd()
m = json.loads((root / 'PUBLICATION_MANIFEST.json').read_text(encoding='utf8'))
for row in m['files']:
    b = (root / row['path']).read_bytes()
    assert len(b) == row['bytes'] and sha256(b).hexdigest() == row['sha256'], row['path']
print(len(m['files']), 'payload files verified')
~~~

このmanifestは元の公開版の保全記録である。後日追加された日本語訳については [日本語版の来歴](TRANSLATION_JP.md) を参照する。

## 2. 形式定理の境界を確認する

[監査モジュール](research/formal/FinalAudit.lean)、[元の目標](research/formal/src/H2Analysis/Model.lean)、[入力A](research/formal/src/H2Analysis/SkeletonCoupling.lean)、[最終宣言](research/formal/src/MeanResponse.lean) を読む。保存済みの型出力は [ここ](certification/evidence/final-type-axioms.txt) にある。cat定理は依然としてAを引数に取る。標準公理だけが出力されることは、その引数自体の証明を意味しない。

## 3. 元の固定ビルド入力を取得する

- 公式 [Lean 4.36.0リリース](https://github.com/leanprover/lean4/releases/tag/v4.36.0)、commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。元のWindows x86-64バイナリは [tool-binaries.json](research/formal/pinned/tool-binaries.json) で特定される。元のWindowsアーカイブのハッシュは公式リリースに掲載されている。
- mathlibのcommit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` と、[固定パッケージ一覧](research/formal/pinned/packages/inventory.json) に記載した厳密なリビジョンのその他8パッケージ。BrownianMotionの固定版 `8fd8dc52830cdd07cf9cc8eadd533e284425fa6f` の26ファイルは既に収録され、元のライセンスが維持されている。
- 元の `unpack_sources.py` は `research/formal/pinned/packages/` にある9個のアーカイブ済みパッケージと、アーカイブ済みのProofWidgets生成資産を要求する。元のバイトレベルのビルドを再現する場合は、厳密に一致するアーカイブ入力を別途取得すること。代わりにgitから依存を取得する場合は、厳密なリビジョン、正規化ソースハッシュ、必要なProofWidgets生成入力を確認する。異なるアーカイブ構成やビルドには新たな来歴記録が必要であり、この版で同等性を主張するものではない。

変更していないrunnerは、ソース来歴の各行、リビジョン固定、Windows実行ファイルのハッシュ、固定された正規化済み上流ソースハッシュを検査する。元の依存入力が入手できた場合、保存されているコマンド列は次のとおりである。

~~~powershell
cd research/formal
python unpack_sources.py C:/h2repro/packages
python rebuild.py --mode full --bin C:/lean-4.36.0-windows/bin --packages C:/h2repro/packages --scratch C:/h2repro/full --logs C:/h2repro/logs
python check_after_build.py C:/h2repro/logs
~~~

これらは例示パスであり、個人の環境のパスではない。パッケージ展開には公開版から除外した厳密なアーカイブが必要となる。新規のscratch・logsディレクトリによって、今回の実行を元の保存済み実行から分離する。`--mode cached` には別の前提条件があるため、全ソース再ビルドとして扱わないこと。[runner](research/formal/rebuild.py)、[unpacker](research/formal/unpack_sources.py)、[ビルド後の検査](research/formal/check_after_build.py)、[モジュール一覧](research/formal/modules.json)、[ソース来歴](research/formal/source-provenance.json) は保持されている。`check_after_build.py` のアーカイブ保全検査では、公開版から除外した元のアーカイブを追加で要求する場合がある。

## 4. 継承した検証記録を比較する

[形式検証の範囲](certification/FORMAL_SCOPE_JP.md)、[result.json](certification/evidence/result.json)、[export.json](certification/evidence/export.json)、[export-records.json](certification/evidence/export-records.json)、[lean4leanの出力](certification/evidence/checker-lean4lean.txt) を参照する。完全exportは523,399,452バイトで、SHA-256は `7bf79f83871e86068243fc9c0720afbefa7ae7e77c044ca25a7cb0fc81882289` である。その本体は収録していない。過去のWindowsでの実行は末端4モジュールと最終exportを検査した。この手順書は新規実行を意味しない。
