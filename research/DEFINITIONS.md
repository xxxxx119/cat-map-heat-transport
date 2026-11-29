# 元の過程、初期法、熱方程式の照合

比較対象は旧稿 PC §§1, 8–13、修復済み REF、および [Model.lean](formal/src/H2Analysis/Model.lean) にある具体的な命題である。原稿の \(N\) は Lean の \(n+3\)。以下の条件は同時に使う。歴史的原稿と全ソースの版は [入力の SHA-256](avs/archives.json) で識別できる。

| 数学的対象 | Lean の定義・証明 | 照合結果 |
|---|---|---|
| 周期鎖と高速写像 | `Site`, `next`, `prev`, `catMap`, `observable`, `quarterTurn` | \(M=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)\) を各サイトのトーラス点に作用させ、成分ごとに小数部分を取る。\(b(y)=\sin(2\pi(y_1+2y_2))\)。\(J(v_1,v_2)=(v_2,-v_1)\)。|
| ODE・一つの時計 | `cellGenerator`, `elapsed`, `cellFlow`, `catState`, `satisfiesCatIVP` | \(s\) は物理時間。全サイトで \(k=\lfloor\sigma+s/\varepsilon\rfloor\)。\(\dot q=p,\ \dot p=-Kq+\varepsilon^{-1/2}b(M^ky_i)Jp_i,\ K=-\Delta+\omega^2I\)。各セルで線形指数を実際の経過時間だけ作用させて時間順に合成する。合法時計で初期値、切替点での連続性、開セル内の微分方程式、\(s\ge0\) での一意性と解の可測性がある。[ODE の形式ソース](formal/src/H2Analysis/ActualSolution.lean)（旧配布ZIPは公開版に含めない） |
| 局所エネルギーと経験測度 | `energyAt`, `totalEnergy`, `observe` | \(e_i=(\lVert p_i\rVert^2+\lVert q_i-q_{i-1}\rVert^2+\omega^2\lVert q_i\rVert^2)/2\)。\(\pi_N=N^{-1}\sum_i e_i\delta_{i/N}\) をテスト関数に作用させた値を有限和として計算する。殻 \(E=N\) と保存則から \(\pi_N\) は確率測度。 |
| 初期同時法 | `Sample`, `Laws`, `fastInFundamentalDomain`, `independentHaarRectangles`, `legalInitial` | 各 \(N\) の slow、全 fast、共通時計の同時法。slow の任意の Borel 集合と fast の半開直方体で確率が積に分解する。これらは積 Borel 集合族を生成する。全 site の積 Haar と slow の独立性が従う。時計は \([0,1)\) に a.s. 入り、slow・fast との相関を許す。 |
| 初期平均・集中 | `initialMean`, `initialVar`, `smoothUnitBall`, `legalInitial` | \(\rho([0,1))=1\) のもと、全ての連続な周期関数で初期期待値が \(\rho\) の積分へ収束する。ある固定 \(m\) の \(C^m\) 単位球上で分散が一様に消失する。Lean は導関数の jet、上限ノルム、\(\forall\delta>0\,\exists n_0\,\forall n\ge n_0\,\forall\varphi\) で記述する。 |
| 第四モーメント | `linearEval`, `fourthMoment` | 一つの \(K_4\) が全サイズ・全てのエネルギー双対単位球上の線形形式を抑える。\(H=\operatorname{diag}(K,I)>0\) なので \((a^\top z)^2\le z^\top H z\) が全 \(z\) で成立することは \(\lVert H^{-1/2}a\rVert\le1\) と同値。 |
| 周期熱方程式 | `waveNumber`, `trigTest`, `diffusion`, `heatMode` | \(k_j=2\pi\lfloor j/2\rfloor\)。偶奇で余弦・正弦を取る。\(j=0,1\) は定数1と零関数。乗数 \(e^{-2Dk_j^2t}\) と初期 Fourier 係数の積は \(\partial_t\rho=2D\partial_u^2\rho\) の弱解の係数。\(D=2/(2+\omega^2+\omega\sqrt{\omega^2+4})\)。 |
| 弱収束と時間 | `heatDistance`, `badEvent`, `catDynamicLLNTarget` | 重み \(2^{-(j+1)}\)、差の絶対値を1で切った全モードの和。観測は \(N^2t\)、超過は元法上の \(\exists t\in[0,T]\)。\(T=0\) を含む。各 \(\omega>0\)、各合法な初期法列、各 \(\alpha>4\)、各 \(T\ge0\)、全列 \(0<\varepsilon_n\le N^{-\alpha}\)、各 \(\delta>0\) の順に量化する。|

**弱距離に関する数学的な同一視。** 台は両端を同一視した単位円周である。各 Fourier 係数が収束すれば三角多項式で収束し、連続周期関数を一様近似できる。確率質量が1なので、一般のテスト関数での積分差は近似誤差の2倍と多項式での差で抑えられる。逆に弱収束は各モードでの収束を与え、距離の尾は有限打ち切り \(J\) 以降で \(2^{-J}\) 以下。熱核半群を初期測度に作用させると上記の全 Fourier 係数が得られる。弱解の各係数はスカラー熱 ODE と初期値で一意に決まり、三角多項式の稠密性から測度も一意に決まる。`catDynamicLLNTarget` が Lean 内で参照するのは、この明示した Fourier 距離と乗数である。一般の位相同型や分布値 PDE の一意性についての独立した Lean 宣言をここで検査したわけではない。

## 一つの初期法で全条件を満たす

\([0,1/2)\) に密度 \(3/2\)、\([1/2,1)\) に密度 \(1/2\) を持つ確率測度を \(\rho\) とする。\(I_i=[i/N,(i+1)/N)\)、\(e_i^*=N\rho(I_i)\) とすれば、奇数サイズも含め \(\sum_i e_i^*=N\)、\(1/2\le e_i^*\le3/2\)。独立対称符号 \(\xi_{i,d}\) で \(q_i=0,\ p_{i,d}=\sqrt{e_i^*}\xi_{i,d}\) とし、全 fast を独立積 Haar、時計を0とする。各標本で \(e_i=e_i^*\)、\(\operatorname{Cov}(p_i)=e_i^*I_2\)。各テスト関数の初期分散は厳密に零である。初期平均と \(\int\varphi\,d\rho\) の差は \(\varphi\) の連続度 \(\omega_\varphi(1/N)\) 以下である。

双対単位条件に状態 \((0,a_p)\) を代入して \(\sum a_{p,i,d}^2\le1\) を得る。\(c_{i,d}=a_{p,i,d}\sqrt{e_i^*}\) とすると、独立符号の四乗の展開から \(\mathbb E|\sum c_{i,d}\xi_{i,d}|^4=3(\sum c_{i,d}^2)^2-2\sum c_{i,d}^4\le27/4\)。一つの法則列が全 \(\omega>0\) に使える。\(\rho([0,1/2))=3/4\) かつ \(\int\sin(2\pi u)\,d\rho=1/\pi\)。この非定数モードが正時間で熱乗数に従うので、初期条件も熱発展もこの例で観測できる。[存在証明](formal/src/NonuniformInitial.lean)・[同じ証人を使う型照合](formal/src/ExpectedNonuniformInitial.lean)

