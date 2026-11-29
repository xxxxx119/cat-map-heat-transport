# Leanの検証が何を確立しているか

[英語原文](FORMAL_SCOPE_EN.md) の日本語訳。新しい機械検証は行っていない。

検証済みのcat定理には、一つの明示的な数学的入力 `oneSiteSkeletonApprox` がある。数学原稿は、独立和に関する結果と模型固有の論証を用いて、指定cat写像についてこの有限時間結合を構成する。そのLean証明項は未完成である。

| H2Path.Model.ResearchQuestion 内の宣言 | 元の型に対して照合した結論 |
|---|---|
| `referenceHydroTheorem_proved` | `ReferenceHydroTheorem`。実際のWienerゲージ解に対する `ReferenceHydroInputs` の三欄を供給する。 |
| `originalSupply_of_skeleton` | `oneSiteSkeletonApprox → OriginalSupply`。共通時計を含む指定された元のcat周辺法則を保存する。 |
| `cat_lln_of_skeleton` | `oneSiteSkeletonApprox → catDynamicLLNTarget`。元の初期法と量化を使用する含意。 |

固定した非定数Fourierモードごとに、参照模型の三評価は、(i) 指定時刻における条件付き平均と熱乗数を掛けた初期観測量との差（エネルギー殻上の全初期状態に一様）、(ii) 初期低速法で平均した条件付き分散、(iii) コンパクト時間区間における確率的な振動を制御する。基盤となる `referenceHydroInputs_proved` はすべての正のスケール列を受け入れる。従来のラッパー `ReferenceHydroTheorem` は、正の時間長と最終cat定理のスケール制約を用いる。供給の構成では時間長0を別途処理する。

[実際の宣言](../research/formal/src/MeanResponse.lean) · [三欄](../research/formal/src/H2Analysis/ReferenceHydro.lean) · [供給と量化](../research/formal/src/H2Analysis/FinalSupply.lean)

形式的なcatの目標は、指定した正の閾値を、明示的な重み付きFourier距離が区間内のある時刻で超える事象の確率を抑える。比較係数は熱乗数 exp(−2Dk²t) を用いる。この距離と円周上の弱収束、およびこの係数と周期熱方程式との通常の同定は数学原稿で与える。別の存在宣言 `nonuniform_legalInitial_exists` は、一つの法則列と極限測度ρの選択を量化する。厳密な値1/πは、ρに関する第一正弦モードの積分である。

[目標の定義](../research/formal/src/H2Analysis/Model.lean) · [数学的同定](../research/DEFINITIONS.md) · [非均一初期法の証人](../research/formal/src/ExpectedNonuniformInitial.lean)

## 固定版から継承する検証

固定ツールチェーンLean 4.36.0を用いた最終統合版は、3,588個のソースモジュール（依存3,370、プロジェクト側218）を直列でコンパイルした。末端4モジュールはkernel replayを受けた。上記の三宣言と非均一初期法の存在定理を根とするexportは、四つの検査で受理された。defaultとparanoidの検査はLeanカーネル実装を共有する。他の実装はlean4leanとnanodaである。exportされた宣言は、推移的に `propext`、`Classical.choice`、`Quot.sound` に依存する。

exportのSHA-256：`7bf79f83871e86068243fc9c0720afbefa7ae7e77c044ca25a7cb0fc81882289`

[元の型・公理出力](evidence/final-type-axioms.txt) · [exportされた宣言](evidence/export-records.json) · [元のビルド結果](evidence/result.json)

提出版v3はLeanソースを変更せず、外部向け文書を改訂した。この公開版は形式ソースと記録済みの結果を保存し、保存した型・公理出力から非公開のパスを除去している。コンパイル、replay、checkerの結果は継承したものであり、この版で再実行したものではない。上記の各結果は当該固定版に由来する。数値的計測は、明示したファイル照合の範囲を認証するものである。数学的論証、引用結果の適用、新規性についての専門家の評価は未完である。
