# H2PATH — human-readable review edition

Reader edition 2 · public-v3 · 7 December 2026

Version DOI: https://doi.org/10.5281/zenodo.24942107

## 日本語

このセットは、公開済みの H2PATH を人が読んで検証できるように、通常の数学論文と日本語ガイドへ組み直したものです。以前の版とその DOI は版履歴に保持しています。

最初に読むファイルは次の二つです。

- **H2PATH_Reader_Edition.pdf（英文・30頁）**：模型、初期仮定、主定理、一サイト強近似、経路比較、参照模型、熱係数、最終接続を一冊にまとめています。数学者の検討用です。
- **H2PATH_Reading_Guide_JA.pdf（日本語・6頁）**：物理的な問い、証明の三段階、平均と分散と時間最大を分ける理由、検査すべき箇所を説明します。

英文論文の付録 B に、読む順序、引用先、固定版の対応原稿、Lean の正確な境界を記しています。Lean のコードを先に読む必要はありません。編集可能な LaTeX 原稿は `paper/`、組版の再現方法は `REPRODUCE.md` にあります。

### 今回の版の位置づけ

元の模型・初期法・共通時計・すべての固定 α > 4・すべての正の ε_N ≤ N^(−α) という範囲を維持しています。公開済み読者版1と凍結された主証明の有限窓部分は CDKM・Young の帰還塔経路です。改訂2では、§4.1 を凍結監査稿 `research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md` §2 に記録されていた直接 reset 構成に差し替えました。時刻・窓幅に一様な定数と共通の Borel 関数を明記し、この部分の CDKM・Young 依存を除きました。§4.2–4.4 と §§5–8 は変更していません。強近似 A の後段では、Zaitsev が記載する Sakhanenko の定理、El Karoui–Tan の可測選択、正則条件付き分布を引き続き使います。A の Lean 証明項は未完です。既存の形式証明の最終境界は `oneSiteSkeletonApprox → catDynamicLLNTarget` のままです。

この読者版2の DOI は https://doi.org/10.5281/zenodo.24942107 です。以前の読者版1（CDKM経由）は https://doi.org/10.5281/zenodo.24849389 にあります。

この版の作成時に新しい Lean ビルドや専門家査読は行っていません。文書検査と有限代数検算の記録は `review/` にあり、いずれも一般証明の正しさを認証するものではありません。研究と本書の作成には AI を使用しています。

## English

This package is a conventional mathematical exposition prepared for independent human review. The 30-page English paper states the model and quantifiers, explains the proof strategy, supplies the intermediate calculations, and separates external analytic inputs from the archived formal results. The 6-page Japanese guide explains the physical question and the verification route.

The paper can be read without knowledge of Lean. Appendix B maps its arguments to the pinned research sources and identifies sensitive steps. Editable LaTeX sources are included in `paper/`.

Published reader edition 1 and the frozen main proof use the CDKM/Young return-tower route for the finite-window step. This reader edition 2 replaces that step in §4.1 by the elementary reset route already recorded in `research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md`, §2. It supplies the exact common-space construction, a Borel window function, and constants uniform in time and window width. The later strong-coupling and transfer arguments are unchanged. CDKM and Young are no longer inputs to the adopted finite-window proof; Sakhanenko–Zaitsev, El Karoui–Tan measurable selection, and regular conditional distributions remain. This edition has version DOI https://doi.org/10.5281/zenodo.24942107. The earlier reader edition remains available at https://doi.org/10.5281/zenodo.24849389. No new Lean build or external expert review was performed. The one-site strong approximation remains unformalized. The archived final formal implication is still:

```
oneSiteSkeletonApprox → catDynamicLLNTarget
```

The mathematical model, initial-law assumptions, common clock, all fixed α > 4, and the full positive ε range are retained. The reference mean-response proof follows the qualitative uniform finite-offset Green-function argument; this edition does not claim a newly formalized sharper rate. The stated variance bound remains the archived bound 6 K₄ / N.

## Source and version

- Frozen research DOI: https://doi.org/10.5281/zenodo.24657701
- Pinned source revision: https://github.com/xxxxx119/cat-map-heat-transport/tree/7b7940cf05a8152726d69bdd2c58676ccf155ace
- Original public archive revision: `a924ed9954ca6bf5b7c39ac56dbe6a90a47842c6`
- Rights notice: https://github.com/xxxxx119/cat-map-heat-transport/blob/7b7940cf05a8152726d69bdd2c58676ccf155ace/RIGHTS.md

No new permission concerning the original research materials is granted by this package. The original rights notice is retained by reference. Third-party papers and the archived Lean source tree are not duplicated here; the paper links to their fixed sources.

The manifest records the exact files in this review package. It checks file identity, not mathematical validity.
