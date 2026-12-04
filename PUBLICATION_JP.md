# H2PATH — 公開研究資料と読者版（日本語）

## 最初に読む資料 — 2026年12月5日・読者版

- **[英文数学論文（PDF・30頁）](reader-edition/2026-12-05/H2PATH_Reader_Edition.pdf)**：模型・仮定・強近似・経路比較・参照極限・最終定理を一本の通常の数学論文にまとめました。
- **[日本語読解・検証ガイド（PDF・6頁）](reader-edition/2026-12-05/H2PATH_Reading_Guide_JA.pdf)**：物理的な問い、証明の流れ、検査すべき接続を説明します。
- [編集可能なLaTeX・再現手順](reader-edition/2026-12-05/) · [読者用セット（ZIP）](reader-edition/downloads/H2PATH_Human_Review_Package_2026-12-05.zip)

Leanのコードを先に読む必要はありません。元の模型・初期法・共通時計・すべての固定 α > 4 と全 ε 域を保持した、独立検討用の新しい解説版です。強近似Aは引用付き紙上証明で、Lean証明項は未完です。最終形式境界は `oneSiteSkeletonApprox → catDynamicLLNTarget` のままです。今回新たなLean再ビルドや専門家査読を実施したという意味ではありません。以下の旧固定版とそのDOIは保存しています。

**Zenodo読者版：** [DOI 10.5281/zenodo.24849389](https://doi.org/10.5281/zenodo.24849389) · [公開記録](https://zenodo.org/records/24849389)。2026年12月5日公開、版 `public-v2`、著者表記 `xxxxx119`（所属表記なし）。この版は読者版と[固定コミット `8ad10e2`](https://github.com/xxxxx119/cat-map-heat-transport/commit/8ad10e201594e642a07028941e1bf3b321814c0d) のリポジトリを収録する。後続の引用・案内文書の変更は、この固定スナップショットには含まれない。

**読者版の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v2) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24849389

**Zenodo旧固定版（public-v1）：** [DOI 10.5281/zenodo.24657701](https://doi.org/10.5281/zenodo.24657701) · [公開記録](https://zenodo.org/records/24657701)。2026年11月30日公開、版 `public-v1`、著者表記 `xxxxx119`（所属表記なし）。DOIは[固定コミット `a924ed9`](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6) の334ファイルを識別するもので、後続のmainブランチの変更を含まない。独立した専門家による検証・優先権評価は未完である。

**旧固定版の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v1) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24657701

public-v1のDOIは元の固定版を保存する。ルートの `PUBLICATION_MANIFEST.json` と `SHA256SUMS.txt` は元の公開版を対象とし、読者版には別の [manifest](reader-edition/2026-12-05/MANIFEST.json) がある。

[英語原文](PUBLICATION.md) · [英文トップページ](README.md) · [日本語README原版](README_JP.md)

**予備的な研究記録。独立した専門家による検証と優先権評価は未完。** 本公開版は、2026年11月26日に固定されたH2PATHの証明と、専門家向け提出版v3に基づく。査読済みの正しさ、cat定理の無条件Lean形式化、世界初の優先権を主張するものではない。

## 日本語で研究を読む

- [研究概要の全文日本語訳](summary/Japanese_Summary.md) · [英文概要PDF（3頁）](summary/English_Summary_revised.pdf) · [英文Markdown](summary/English_Summary_revised.md)
- [統合数学原稿（日本語原版）](research/PROOF.md) · [定義と初期データ](research/DEFINITIONS.md)
- [cat固有の強近似A](research/manuscripts/H2PATH_PC_AUDIT_1_proof.md) · [引用条件](research/A_CITATION_AUDIT.md) · [Zaitsev定理との照合（日本語訳）](references/Zaitsev_Theorem_1_crosswalk_JP.md)
- [参照模型の大数の法則](research/manuscripts/H2PATH_REF_DISS_1_proof_repaired.md) · [平均応答](research/manuscripts/MeanResponse.md) · [非均一初期法](research/manuscripts/NonuniformInitial.md)
- [先行研究と比較の範囲](research/CLO_COMPARISON.md)
- [形式検証の範囲（日本語訳）](certification/FORMAL_SCOPE_JP.md) · [証明の到達状況（日本語訳）](PROOF_STATUS_JP.md) · [再現手順と依存関係（日本語訳）](REPRODUCE_JP.md)
- [Leanソース](research/formal/src) · [厳密な目標](research/formal/src/H2Analysis/Model.lean) · [Aの定義](research/formal/src/H2Analysis/SkeletonCoupling.lean) · [最終宣言](research/formal/src/MeanResponse.lean) · [監査モジュール](research/formal/FinalAudit.lean)
- [AI利用（日本語訳）](AI_DISCLOSURE_JP.md) · [第三者資料の権利（日本語訳）](RIGHTS_JP.md) · [固定版の来歴と照合情報](PUBLICATION_MANIFEST.json) · [SHA-256一覧](SHA256SUMS.txt) · [日本語訳の来歴](TRANSLATION_JP.md)

## アーカイブの範囲

公開版にはv3-FIRST-SENDの全234 Leanファイルがバイト単位で保存されている。これには統合プロジェクトの218モジュール（うち26件は固定BrownianMotion依存）が含まれる。また、ソース来歴表が要求する旧版ソースのコピーと固定メタデータ、元のrunnerスクリプト、最終検証証拠の一部も含む。ソース来歴表の260行すべてが収録ファイルと照合されている。元の数学的主張、仮定、結合、証明項を変更していない。公開用のリンク編集と検証ログにある個人の絶対パスの除去はmanifestに記録されている。

公開版には私的なやり取り・専門家への依頼文、内部AI・AVS監査記録、旧内部ZIP、第三者論文PDF、外部依存ZIP、生成済みProofWidgets資産、大容量のraw proof exportを含めない。依存の固定情報と選択した保存済み出力を収録するが、公開版だけで元の全実行を再現できるという意味ではない。新たなLeanビルドやchecker実行を主張するものではない。

元のv3-FIRST-SEND ZIPのSHA-256：`15ef34292f1b01c6553cdfb0d555680e78ac3ccaf20b2147a98c3e38481f5603`。この値は固定した入力を特定するものであり、新しい公開アーカイブの値ではない。元の公開manifestは固定版のpayloadを特定する。

日本語翻訳はこの固定版に対する文書追加であり、証明や検証結果の変更ではない。
