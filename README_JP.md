# H2PATH：cat写像駆動調和鎖の動的大数の法則

## 読者版2 — 2026年12月7日（public-v3）

- **[英文数学論文](reader-edition/2026-12-07/H2PATH_Reader_Edition.pdf)**：§4.1の有限窓補題を直接リセット構成で証明する読者版です。
- **[日本語読解・検証ガイド](reader-edition/2026-12-07/H2PATH_Reading_Guide_JA.pdf)**
- [読者版2・編集可能なLaTeX・再現手順](reader-edition/2026-12-07/) · [読者版の履歴](reader-edition/README.md)

§4.1の直接リセット構成は、[固定した強近似監査稿の§2](research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md) に基づきます。固定研究資料と公開済み読者版1では、有限窓にCDKMの帰還・塔の経路を用いています。読者版2で採用する有限窓証明にはCDKM・Youngを用いません。一サイト結合の後段では、Zaitsevが記載したSakhanenkoの独立和定理、El Karoui–Tanの可測選択、および正則条件付き分布を引き続き用います。

模型・初期法・共通時計・すべての固定 α > 4 と全 ε 域は変わりません。Aは引き続き未形式化で、最終形式境界は `oneSiteSkeletonApprox → catDynamicLLNTarget` のままです。新たなLean再ビルドや専門家の承認を主張するものではありません。主たる引用と `CITATION.cff` は読者版2（`public-v3`）を識別します。以前の版も下記から参照できます。

**Zenodo読者版2：** [DOI 10.5281/zenodo.24942107](https://doi.org/10.5281/zenodo.24942107) · [公開記録](https://zenodo.org/records/24942107)。版 `public-v3`、2026年12月7日、著者表記 `xxxxx119`（所属表記なし）。

**読者版2の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v3) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24942107

**検証対象の区別：** [public-v3のリポジトリmanifest](PUBLICATION_MANIFEST_public-v3.json) と [public-v3のSHA-256一覧](SHA256SUMS_public-v3.txt) は、この2個の一覧ファイル自身を除く、固定したpublic-v3リポジトリZIPの全内容を対象とします。照合するのはこの固定ZIPであり、後日のブランチではありません。`CITATION.cff` へのcommit追記を含む後続変更は、その固定版の対象外です。ルートの [PUBLICATION_MANIFEST.json](PUBLICATION_MANIFEST.json) と [SHA256SUMS.txt](SHA256SUMS.txt) は、保存された **public-v1の記録**であり、現行リポジトリとは一致しません。旧一覧は元のpublic-v1アーカイブまたは厳密に固定した当時のcheckoutに対してだけ使用してください。読者版2には別の [パッケージmanifest](reader-edition/2026-12-07/MANIFEST.json) もあります。[検証手順](REPRODUCE.md)を参照してください。

## 以前の読者版1 — 2026年12月5日（public-v2）

- [英文数学論文（PDF・30頁）](reader-edition/2026-12-05/H2PATH_Reader_Edition.pdf) · [日本語読解・検証ガイド（PDF・6頁）](reader-edition/2026-12-05/H2PATH_Reading_Guide_JA.pdf)
- [公開済みソース・再現手順](reader-edition/2026-12-05/) · [公開済み読者用セット（ZIP）](reader-edition/downloads/H2PATH_Human_Review_Package_2026-12-05.zip)

**Zenodo公開済み読者版1：** [DOI 10.5281/zenodo.24849389](https://doi.org/10.5281/zenodo.24849389) · [公開記録](https://zenodo.org/records/24849389)。2026年12月5日公開、版 `public-v2`、著者表記 `xxxxx119`（所属表記なし）。この旧版はCDKMの帰還・塔の経路を用い、読者版1と[固定コミット `8ad10e2`](https://github.com/xxxxx119/cat-map-heat-transport/commit/8ad10e201594e642a07028941e1bf3b321814c0d) のリポジトリを収録します。読者版2や後続のブランチ更新は含まれません。

**公開済み読者版1の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v2) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24849389

**Zenodo旧固定版（public-v1）：** [DOI 10.5281/zenodo.24657701](https://doi.org/10.5281/zenodo.24657701) · [公開記録](https://zenodo.org/records/24657701)。2026年11月30日公開、版 `public-v1`、著者表記 `xxxxx119`（所属表記なし）。DOIは[固定コミット `a924ed9`](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6) の334ファイルを識別するもので、後続のmainブランチの変更を含まない。独立した専門家による検証・優先権評価は未完である。

**旧固定版の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v1) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24657701

外部の数学者による検証・新規性評価は未完です。本公開版は2026年11月26日に固定した研究原稿およびv3提出版を基準とする予備的研究記録です。

指定cat写像、正弦観測量、元の初期法・共通時計の下で、任意の固定 α > 4 および全ての列 0 < ε_N ≤ N^(−α) について、経験エネルギー測度が固定有限拡散時間区間上で周期熱流へ一様に確率収束するという定理候補を示します。

Wiener参照模型の平均応答・分散・時間振動と、強近似Aから元のcat模型への輸送はLeanで形式化されています。A自体は引用付き紙上証明で、Lean証明項は未供給です。最終境界は `oneSiteSkeletonApprox → catDynamicLLNTarget` です。

[公開版の目次](PUBLICATION.md) · [英文概要PDF](summary/English_Summary_revised.pdf) · [固定した統合証明](research/PROOF.md) · [元の定義](research/DEFINITIONS.md) · [形式検証の範囲](certification/FORMAL_SCOPE_EN.md) · [再現手順](REPRODUCE.md)

AIの利用、引用依存、未確認事項を明記し、内部監査や私的情報は公開対象から除外しています。元の公開整理では、固定した数学原稿の主張やLean証明項を変更したり、Leanを再ビルドしたりしていません。読者版2（`public-v3`）は、固定研究資料を保った別の読者版です。
