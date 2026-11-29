# 元の参照過程のエネルギー殻上の平均応答

固定した \(\omega>0\)、モード \(j\)、巨視的時間上限 \(T\geq0\) を取る。\(N=\mathrm{size}(n)=n+3\)、\(k=\mathrm{waveNumber}(j)\) と書く。証明の対象は、確定初期状態 \(z\) から出発する元の物理参照解のエネルギー観測量である。その Wiener 平均を \(Y_z(t)\) とする。最終的な \(N\) の閾値は \(\omega,j,T,\delta\) に依存してよく、\(z\)、正の \(\varepsilon\)、\(t\in[0,T]\) に共通である。[最終宣言](lean/MeanResponse.lean)・[元の積分への型照合](lean/ExpectedMeanResponse.lean)

## 時間積分された相関

`meanOcc` は、時間 \(N^2s\) における観測量の Wiener 平均を \(0\le s\le t\) で積分する。全初期状態は \(E(z)=N\) を満たす。角度と初期状態を固定した各経路でエネルギーが保存されるので、有界な観測量の時間積分も殻上の確定上界を持つ。二次形式の生成子の時間積分は、両端の期待値の差を \(N^2\) で割ったものになる。[占有平均と Dynkin 評価](lean/MeanOccupation.lean)

重み \(\varphi_i=\mathrm{trigTest}(j,i/N)\) を使い、\(N^{-1}\sum_i\varphi_i q_i\cdot q_{i+d}\) と同じ形の運動量観測量の占有平均を \(Q_d,P_d\) と書く。周期シフトを整数 \(d\) ごとに定義する。\(d\ne0\) を固定したとき、十分大きい \(N\) では二つの site は異なる。また隣り合う重みの差は \(|k|/N\) 以下である。[周期シフト](lean/MeanShift.lean)・[全初期状態と時刻の量化](lean/MeanWindow.lean)

位置と運動量の積の生成子を計算すると、\(a=\omega^2+2\) に対して
\[
aQ_d-Q_{d+1}-Q_{d-1}-P_d\longrightarrow0
\]
を得る。異なる site の交差エネルギーには \(-P_d/4\) が現れ、\(d\ne0\) を固定するごとに \(P_d\longrightarrow0\) を得る。両計算で生じる隣接重みの誤差はエネルギー殻から評価する。[生成子と空間誤差](lean/MeanPoissonBounds.lean)・[元の過程への適用](lean/MeanRecurrence.lean)

## ピン止め Green 関数

\(a>2\) なので離散作用素 \(aI-S-S^{-1}\) を有界列上で逆にできる。実装では、一様有界な列の残差が固定した各 \(d\) でゼロへ行くとき、隣接平均を反復し \(2/a<1\) を使って誤差を消す。既存の `pinGreen` が満たす格子方程式を当てはめると、\(Q_d-G_\omega(d)P_0\longrightarrow0\) が従う。\(P_0\) 自身の収束を要求する箇所はない。[逆変換と輸送係数](lean/MeanGreen.lean)

重み付きエネルギー \(e\) と局所量 \(u\) は、この計算に必要な \(Q_0,Q_1,Q_2,P_0\) で表せる。重みの付け替えの誤差は \(O(1/N)\) である。元の輸送係数恒等式により、\(u-D(\omega)e\) の \(P_0\) 係数が消える。従ってこの差の占有平均は、殻上の全 \(z\)、全正 \(\varepsilon\)、全 \(t\in[0,T]\) に一様にゼロへ行く。[局所量の恒等式](lean/MeanGreenLocal.lean)・[時間積分後の誤差](lean/MeanGreenOccupation.lean)・[一様置換](lean/MeanGreenReplacement.lean)

## 熱乗数への収束

元の有限格子の固有値は \(\mu_{j,N}=N^2(2-2\cos(k/N))\longrightarrow k^2\)。熱モードの平均の増分は、補正項の生成子の占有平均と、\(u\) のモードの占有平均の \(-2\mu_{j,N}\) 倍の和に等しい。前向きマルチンゲールの確定初期状態での平均がゼロなので、前者を補正項の両端の差で評価できる。\(D=D(\omega)\) と書くと、スカラー積分方程式の残差
\[
\left|Y_z(t)-Y_z(0)+2Dk^2\int_0^tY_z(s)\,ds\right|
\]
は \(24|k|/N + 2D(k^2-\mu_{j,N})T + 2k^2|\mathrm{meanOcc}(u-De)|\) 以下である。各項を上の一様評価でゼロへ送る。積分因子による安定性評価から、残差が区間全体で \(R\) 以下なら \(Y_z(t)-e^{-2Dk^2t}Y_z(0)\) の絶対値は \(2R\) 以下である。[有限格子の乗数](lean/MeanVolterraFourier.lean)・[符号付きドリフト](lean/MeanVolterraFDR.lean)・[安定性](lean/MeanVolterraStability.lean)・[誤差予算](lean/MeanVolterra.lean)

既存の `heatMode_conditionalMean` により、全正 \(\varepsilon\) に対して \(Y_z(t)\) は同じ後退半群の `heatModeValue` に等しい。これを \(\varepsilon=1\) で用いると半群そのものの殻上の一様収束が得られ、再び任意の正 \(\varepsilon\) で用いると、同じ \(N\) の閾値で元の条件付き平均の一様収束が得られる。元の `meanResponse` への代入は時刻とモードの範囲の制限だけで済む。`ReferenceHydroInputs` の他の二欄には既存の分散と時間振動の証明を使う。[最終接続](lean/MeanResponse.lean)
