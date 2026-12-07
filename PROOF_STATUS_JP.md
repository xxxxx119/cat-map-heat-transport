# 証明の状態

[英語原文](PROOF_STATUS.md) の日本語訳。

[読者版2](reader-edition/2026-12-07/) は、**2026年12月7日付の `public-v3`** です。[DOI 10.5281/zenodo.24942107](https://doi.org/10.5281/zenodo.24942107) がこの版を識別します。以前の [public-v2のDOI](https://doi.org/10.5281/zenodo.24849389) は、有限窓にCDKMの帰還・塔の経路を用いた読者版1（2026年12月5日）のものです。

| 対象 | 状態 |
|---|---|
| すべての固定 α > 4 に対する指定cat写像の動的大数の法則 | 引用付きの数学的証明原稿を固定。独立した専門家による検証待ち。 |
| 固定研究資料・公開済み読者版1のA（`oneSiteSkeletonApprox`） | 有限窓をCDKMの帰還・塔の経路から得る、模型固有の紙上構成。Lean証明項は未供給。 |
| 読者版2・§4.1におけるAの有限窓部分 | [固定した強近似監査稿の§2](research/manuscripts/AUDIT_A_STRONG_APPROXIMATION.md) にある直接リセット構成から、同じ有限窓補題を証明。この有限窓証明にはCDKM・Youngを用いない。Aは引き続き未形式化。 |
| `referenceHydroTheorem_proved` | 実際のWiener参照過程の平均応答、分散、時間振動に対する検査済みLean証明。 |
| `originalSupply_of_skeleton` | Aから `OriginalSupply` への検査済み含意。 |
| `cat_lln_of_skeleton` | Aから `catDynamicLLNTarget` への検査済み含意。**FORMAL_CONDITIONAL（条件付き形式証明）**。 |
| 非均一初期法 | 全正のピン止め強度に一つの法則列を用いる、検査済みの存在定理。 |
| 優先権・一般化・外部査読 | 未確立。 |

一サイト結合の論証では、Zaitsevが記載したSakhanenkoの独立和定理、El Karoui–Tanの可測選択、および正則条件付き分布を引き続き用います。紙上証明の改訂によって、固定した形式境界 `oneSiteSkeletonApprox → catDynamicLLNTarget` は変わりません。AのLean証明項を供給するものではありません。

継承した全ソースビルドでは、3,588モジュール（外部3,370、プロジェクト側218。後者は固定BrownianMotionの26モジュールを含む）をコンパイルし、末端4モジュールをreplayし、1個のexportを四方式のcheckerで検査した（default Leanとparanoidはカーネル実装を共有し、lean4leanとnanodaは別の実装である）。四つの指定宣言の推移的公理は標準三公理であった。これによってAが証明済みになるわけではない。

元の公開版の準備では、ファイル保全とハッシュを照合したのであり、数学的証明を新たに検査したわけではない。[形式検証の範囲](certification/FORMAL_SCOPE_JP.md)、[非公開パスを除去した型・公理出力](certification/evidence/final-type-axioms.txt)、[ビルド結果](certification/evidence/result.json)、[exportのメタデータ](certification/evidence/export-records.json)を参照されたい。元の大容量のraw exportは収録していない。
