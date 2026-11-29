# H2PATH：cat写像駆動調和鎖の動的大数の法則

外部の数学者による検証・新規性評価は未完です。本公開版は2026年11月26日に固定した研究原稿およびv3提出版を基準とする予備的研究記録です。

指定cat写像、正弦観測量、元の初期法・共通時計の下で、任意の固定 α > 4 および全ての列 0 < ε_N ≤ N^(−α) について、経験エネルギー測度が固定有限拡散時間区間上で周期熱流へ一様に確率収束するという定理候補を示します。

Wiener参照模型の平均応答・分散・時間振動と、強近似Aから元のcat模型への輸送はLeanで形式化されています。A自体は引用付き紙上証明で、Lean証明項は未供給です。最終境界は `oneSiteSkeletonApprox → catDynamicLLNTarget` です。

[公開版の目次](PUBLICATION.md) · [英文概要PDF](summary/English_Summary_revised.pdf) · [統合証明](research/PROOF.md) · [元の定義](research/DEFINITIONS.md) · [形式検証の範囲](certification/FORMAL_SCOPE_EN.md) · [再現手順](REPRODUCE.md)

AIの利用、引用依存、未確認事項を明記し、内部監査や私的情報は公開対象から除外しています。今回の公開整理で数学原稿の主張やLean証明項を変更したり、Leanを再ビルドしたりしていません。
