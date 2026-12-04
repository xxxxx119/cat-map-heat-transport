# H2PATH：cat写像駆動調和鎖の動的大数の法則

## 最初に読む資料 — 2026年12月5日・読者版

- **[英文数学論文（PDF・30頁）](reader-edition/2026-12-05/H2PATH_Reader_Edition.pdf)**：模型・仮定・強近似・経路比較・参照極限・最終定理を一本の通常の数学論文にまとめました。
- **[日本語読解・検証ガイド（PDF・6頁）](reader-edition/2026-12-05/H2PATH_Reading_Guide_JA.pdf)**：物理的な問い、証明の流れ、検査すべき接続を説明します。
- [編集可能なLaTeX・再現手順](reader-edition/2026-12-05/) · [読者用セット（ZIP）](reader-edition/downloads/H2PATH_Human_Review_Package_2026-12-05.zip)

Leanのコードを先に読む必要はありません。元の模型・初期法・共通時計・すべての固定 α > 4 と全 ε 域を保持した、独立検討用の新しい解説版です。強近似Aは引用付き紙上証明で、Lean証明項は未完です。最終形式境界は `oneSiteSkeletonApprox → catDynamicLLNTarget` のままです。今回新たなLean再ビルドや専門家査読を実施したという意味ではありません。以下の旧固定版とそのDOIは保存しています。

**Zenodo読者版：** [DOI 10.5281/zenodo.24849389](https://doi.org/10.5281/zenodo.24849389) · [公開記録](https://zenodo.org/records/24849389)。2026年12月5日公開、版 `public-v2`、著者表記 `xxxxx119`（所属表記なし）。この版は読者版と[固定コミット `8ad10e2`](https://github.com/xxxxx119/cat-map-heat-transport/commit/8ad10e201594e642a07028941e1bf3b321814c0d) のリポジトリを収録する。後続の引用・案内文書の変更は、この固定スナップショットには含まれない。

**読者版の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v2) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24849389

**Zenodo旧固定版（public-v1）：** [DOI 10.5281/zenodo.24657701](https://doi.org/10.5281/zenodo.24657701) · [公開記録](https://zenodo.org/records/24657701)。2026年11月30日公開、版 `public-v1`、著者表記 `xxxxx119`（所属表記なし）。DOIは[固定コミット `a924ed9`](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6) の334ファイルを識別するもので、後続のmainブランチの変更を含まない。独立した専門家による検証・優先権評価は未完である。

**旧固定版の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v1) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24657701

外部の数学者による検証・新規性評価は未完です。本公開版は2026年11月26日に固定した研究原稿およびv3提出版を基準とする予備的研究記録です。

指定cat写像、正弦観測量、元の初期法・共通時計の下で、任意の固定 α > 4 および全ての列 0 < ε_N ≤ N^(−α) について、経験エネルギー測度が固定有限拡散時間区間上で周期熱流へ一様に確率収束するという定理候補を示します。

Wiener参照模型の平均応答・分散・時間振動と、強近似Aから元のcat模型への輸送はLeanで形式化されています。A自体は引用付き紙上証明で、Lean証明項は未供給です。最終境界は `oneSiteSkeletonApprox → catDynamicLLNTarget` です。

[公開版の目次](PUBLICATION.md) · [英文概要PDF](summary/English_Summary_revised.pdf) · [統合証明](research/PROOF.md) · [元の定義](research/DEFINITIONS.md) · [形式検証の範囲](certification/FORMAL_SCOPE_EN.md) · [再現手順](REPRODUCE.md)

AIの利用、引用依存、未確認事項を明記し、内部監査や私的情報は公開対象から除外しています。今回の公開整理で数学原稿の主張やLean証明項を変更したり、Leanを再ビルドしたりしていません。
