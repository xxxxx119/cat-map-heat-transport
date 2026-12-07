# H2PATH — 公開研究資料と読者版（日本語）

## 読者版2 — 2026年12月7日（public-v3）

- **[英文数学論文](reader-edition/2026-12-07/H2PATH_Reader_Edition.pdf)**：§4.1の有限窓補題を直接リセット構成で証明する読者版です。
- **[日本語読解・検証ガイド](reader-edition/2026-12-07/H2PATH_Reading_Guide_JA.pdf)**
- [読者版2・編集可能なLaTeX・再現手順](reader-edition/2026-12-07/) · [読者版の履歴](reader-edition/README.md)

§4.1の直接リセット構成は、[固定した強近似監査稿の§2](research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md) に基づきます。固定研究資料と公開済み読者版1では、有限窓にCDKMの帰還・塔の経路を用いています。読者版2で採用する有限窓証明にはCDKM・Youngを用いません。一サイト結合の後段では、Zaitsevが記載したSakhanenkoの独立和定理、El Karoui–Tanの可測選択、および正則条件付き分布を引き続き用います。

模型・初期法・共通時計・すべての固定 α > 4 と全 ε 域は変わりません。Aは引き続き未形式化で、最終形式境界は `oneSiteSkeletonApprox → catDynamicLLNTarget` のままです。新たなLean再ビルドや専門家の承認を主張するものではありません。主たる引用と `CITATION.cff` は読者版2（`public-v3`）を識別します。以前の版も下記から参照できます。

**Zenodo読者版2：** [DOI 10.5281/zenodo.24942107](https://doi.org/10.5281/zenodo.24942107) · [公開記録](https://zenodo.org/records/24942107)。版 `public-v3`、2026年12月7日、著者表記 `xxxxx119`（所属表記なし）。

**読者版2の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v3) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24942107

## 以前の読者版1 — 2026年12月5日（public-v2）

- [英文数学論文（PDF・30頁）](reader-edition/2026-12-05/H2PATH_Reader_Edition.pdf) · [日本語読解・検証ガイド（PDF・6頁）](reader-edition/2026-12-05/H2PATH_Reading_Guide_JA.pdf)
- [公開済みソース・再現手順](reader-edition/2026-12-05/) · [公開済み読者用セット（ZIP）](reader-edition/downloads/H2PATH_Human_Review_Package_2026-12-05.zip)

**Zenodo公開済み読者版1：** [DOI 10.5281/zenodo.24849389](https://doi.org/10.5281/zenodo.24849389) · [公開記録](https://zenodo.org/records/24849389)。2026年12月5日公開、版 `public-v2`、著者表記 `xxxxx119`（所属表記なし）。この旧版はCDKMの帰還・塔の経路を用い、読者版1と[固定コミット `8ad10e2`](https://github.com/xxxxx119/cat-map-heat-transport/commit/8ad10e201594e642a07028941e1bf3b321814c0d) のリポジトリを収録します。読者版2や後続のブランチ更新は含まれません。

**公開済み読者版1の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v2) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24849389

**Zenodo旧固定版（public-v1）：** [DOI 10.5281/zenodo.24657701](https://doi.org/10.5281/zenodo.24657701) · [公開記録](https://zenodo.org/records/24657701)。2026年11月30日公開、版 `public-v1`、著者表記 `xxxxx119`（所属表記なし）。DOIは[固定コミット `a924ed9`](https://github.com/xxxxx119/cat-map-heat-transport/commit/a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6) の334ファイルを識別するもので、後続のmainブランチの変更を含まない。独立した専門家による検証・優先権評価は未完である。

**旧固定版の引用形式：** xxxxx119 (2026). *A dynamic law of large numbers for heat transport under cat-map forcing* (public-v1) [Preprint]. Zenodo. https://doi.org/10.5281/zenodo.24657701

**検証対象の区別：** [public-v3のリポジトリmanifest](PUBLICATION_MANIFEST_public-v3.json) と [public-v3のSHA-256一覧](SHA256SUMS_public-v3.txt) は、この2個の一覧ファイル自身を除く、固定したpublic-v3リポジトリZIPの全内容を対象とします。照合するのはこの固定ZIPであり、後日のブランチではありません。`CITATION.cff` へのcommit追記を含む後続変更は、その固定版の対象外です。ルートの [PUBLICATION_MANIFEST.json](PUBLICATION_MANIFEST.json) と [SHA256SUMS.txt](SHA256SUMS.txt) は、保存された **public-v1の記録**であり、現行リポジトリとは一致しません。旧一覧は元のpublic-v1アーカイブまたは厳密に固定した当時のcheckoutに対してだけ使用してください。読者版2には別の [パッケージmanifest](reader-edition/2026-12-07/MANIFEST.json) もあります。[検証手順](REPRODUCE.md)を参照してください。 以前の読者版1の [manifest](reader-edition/2026-12-05/MANIFEST.json) も保存しています。`CITATION.cff` は読者版2を対象とします。

[英語原文](PUBLICATION.md) · [英文トップページ](README.md) · [日本語README原版](README_JP.md)

**予備的な研究記録。独立した専門家による検証と優先権評価は未完。** 本公開版は、2026年11月26日に固定されたH2PATHの証明と、専門家向け提出版v3に基づく。査読済みの正しさ、cat定理の無条件Lean形式化、世界初の優先権を主張するものではない。

## 概要と固定研究資料を日本語で読む

- [研究概要の全文日本語訳](summary/Japanese_Summary.md) · [英文概要PDF（3頁）](summary/English_Summary_revised.pdf) · [英文Markdown](summary/English_Summary_revised.md)
- [統合数学原稿（日本語原版）](research/PROOF.md) · [定義と初期データ](research/DEFINITIONS.md)
- [cat固有の強近似A](research/manuscripts/H2PATH_PC_AUDIT_1_proof.md) · [旧帰還・塔経路の引用条件](research/A_CITATION_AUDIT.md) · [Zaitsev定理との照合（日本語訳）](references/Zaitsev_Theorem_1_crosswalk_JP.md)
- [参照模型の大数の法則](research/manuscripts/H2PATH_REF_DISS_1_proof_repaired.md) · [平均応答](research/manuscripts/MeanResponse.md) · [非均一初期法](research/manuscripts/NonuniformInitial.md)
- [先行研究と比較の範囲](research/CLO_COMPARISON.md)
- [形式検証の範囲（日本語訳）](certification/FORMAL_SCOPE_JP.md) · [証明の到達状況（日本語訳）](PROOF_STATUS_JP.md) · [現行版・固定版の検証手順](REPRODUCE.md) · [旧公開版の再現手順（日本語訳）](REPRODUCE_JP.md)
- [Leanソース](research/formal/src) · [厳密な目標](research/formal/src/H2Analysis/Model.lean) · [Aの定義](research/formal/src/H2Analysis/SkeletonCoupling.lean) · [最終宣言](research/formal/src/MeanResponse.lean) · [監査モジュール](research/formal/FinalAudit.lean)
- [AI利用（日本語訳）](AI_DISCLOSURE_JP.md) · [第三者資料の権利（日本語訳）](RIGHTS_JP.md) · [保存済みpublic-v1の来歴](PUBLICATION_MANIFEST.json) · [保存済みpublic-v1のSHA-256一覧](SHA256SUMS.txt) · [日本語訳の来歴](TRANSLATION_JP.md)

## アーカイブの範囲

元の公開版にはv3-FIRST-SENDの全234 Leanファイルがバイト単位で保存されている。これには統合プロジェクトの218モジュール（うち26件は固定BrownianMotion依存）が含まれる。また、ソース来歴表が要求する旧版ソースのコピーと固定メタデータ、元のrunnerスクリプト、最終検証証拠の一部も含む。ソース来歴表の260行すべてが収録ファイルと照合されている。元の数学的主張、仮定、結合、証明項を変更していない。公開用のリンク編集と検証ログにある個人の絶対パスの除去はmanifestに記録されている。

公開版には私的なやり取り・専門家への依頼文、内部AI・AVS監査記録、旧内部ZIP、第三者論文PDF、外部依存ZIP、生成済みProofWidgets資産、大容量のraw proof exportを含めない。依存の固定情報と選択した保存済み出力を収録するが、公開版だけで元の全実行を再現できるという意味ではない。新たなLeanビルドやchecker実行を主張するものではない。

元のv3-FIRST-SEND ZIPのSHA-256：`15ef34292f1b01c6553cdfb0d555680e78ac3ccaf20b2147a98c3e38481f5603`。この値は固定した入力を特定するものであり、新しい公開アーカイブの値ではない。元の公開manifestは固定版のpayloadを特定する。

保存済みの日本語研究概要・形式範囲の翻訳は、固定版に対する文書追加であり、証明や検証結果の変更ではありません。
