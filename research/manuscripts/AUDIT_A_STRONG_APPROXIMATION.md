# A　指定catの有限時間最大 \(L^2\) 強近似

**数学判定　VERIFIED（明示した既知定理の下）**。固定した \(M,b\) に対し、ある \(C<\infty\) があり、各整数 \(L\ge1\) ごとに、Haar初期点 \(y\) と標準Brownian運動 \(B\) を結合して

\[
\left\|\max_{0\le n\le L}\left|\sum_{j=0}^{n-1}b(M^jy)-B(n)/\sqrt{2}\right|\right\|_2
\le C[1+\log(2+L)]^2
\]

を得る。\(C\) は \(N,\varepsilon,L\) に依存しない。各 \(L\) の結合は異なってよい。以下は数学上の再構成であり、強近似そのもののLean宣言をビルドしたという判定は行っていない。原稿位置は凍結した PC 原稿 §§2–8。以前の監査の採否は入力に使用しなかった。

## 1　引用と適用範囲

Young の著者稿 §6, Theorem 4(a)（PDF 29頁）は Anosov を含む \(C^2\) Axiom A attractor に Part I のreturn構造と指数tailを与える。今回 \(M\) は行列式1、固有値 \((3+\sqrt5)/2\) とその逆数をもち、平坦なトーラス上で一様双曲的。面積Haarは不変、安定・不安定平行四辺形上の条件付き測度は各方向のLebesgue型である。任意の正整数 \(p\) について \(M^p\) に周期的な非零整数周波数がなく、FourierでHaarのエルゴード性（さらに混合性）が従う。Young のquotientに現れる不安定方向の倍率は長さ \(r\) の枝上で一定 \(\lambda^r\)、安定ホロノミーは平行移動となる。[Young, Part I および §6](https://cims.nyu.edu/~lsy/papers/towers-billiards.pdf)

CDKM v2 §2.1.1 の要件は、可測なreturn partitionと符号、誘導測度の持上げ、(2.1) の両端からの指数距離制御、(2.2) の中間時刻距離制御、安定葉商のfull-branch性と歪み制御である。Young の局所積長方形のreturn stripを使う。初期点を安定・不安定葉の交点でつなぐと、第 \(j\) 時刻の安定成分は初期安定差の \(\lambda^{-j}\) 倍、不安定成分は終端不安定差の \(\lambda^{-(r-j)}\) 倍。同じstripから同じ終端長方形へ写るリフトを用いれば (2.2) を得る。共通の \(s\) 枝の間でこの計算を繰り返せば、誘導時刻 \(j\) で距離は \(C(\lambda^{-j}+\lambda^{-(s-j)})\) 以下（各枝は最低一時刻）で (2.1)。Young の積構造の枝は安定飽和し、不安定商の各枝が基底全幅を覆う。局所線形座標では逆Jacobianは枝ごとに一定。可算の枝の二側符号は入れ子の閉長方形から得られ、境界は可測に処理し零測度を除ける。Young のreturn測度の持上げはSRBで、ここではHaar。独立の具体的なHaar構成を次節に与える。

CDKM Theorem 2.4（v2 6頁）は Lipschitz な測度保存半共役と指数return momentを与える（指数定数の縮小を許す）。§§3.2–3.4 は同法則の二側軌道と iid innovations。aperiodicな鎖の Proposition 3.5(4) はroof tailからmeeting time tailを与える。§3.5 の未来のspliceと (3.5) の条件付き平均、Proposition 3.8(2)（14–15頁）は、元の \(X_i\) に対して **同時に同じinnovation列** の有限window関数 \(X_i^{(m)}\) が \(\mathbb E|X_i-X_i^{(m)}|\le C_0 e^{-c_0m}\) を満たすための入力である。spliceの未来は同じtransition lawに従い、条件付き平均は中心化とsup normを保つ。二側定常性から時刻によらず同一のwindow関数を選ぶ。いずれの段階でも a.s. ASIP のランダム定数のmomentを使わない。[CDKM, arXiv:2307.12714v2, §§2.1.1, 2.1.3, 3.2–3.5](https://arxiv.org/pdf/2307.12714v2)

stationary towerのroof値のgcd \(p>1\) なら、レベルが \(0\bmod p\) の成分は質量 \(1/p\)。その正規化測度の半共役像 \(\nu\) は \(\nu\le p\,\mathrm{Haar}\) かつ \(M^p\) 不変なのでHaarに等しい。\(p\) ステップ写像はroof \(h/p\)、gcd 1、指数tailをもち、\(b_p=\sum_{j<p}b\circ M^j\) はbounded Lipschitz。異なる正整数時刻の \((M^t)^\top(1,2)\) は符号込みで一致しないため、Haar直交性よりブロック分散 \(p/2\)、異ブロックcovariance 0。標準運動 \(B_*\) のブロック時間を \(B(t)=\sqrt p\,B_*(t/p)\) で原時間に戻すと所要係数 \(1/\sqrt2\) になる。端数の観測和は \(p\|b\|_\infty\) 以下、固定長 \(p\) のBrownian区間最大の全区間 \(L^2\) 費用は \(O_p(\sqrt{\log(2+L)})\)。必要なら最後のブロックを切り上げ、有限ブロック和を条件とするHaar初期点の正則条件付き分布で元軌道を復元する。原稿95行の参照先「§9末尾」の実位置は「§7末尾」。数式・時刻単位に影響はない。

## 2　指定行列での独立な有限window証明

以下の構成は§1のtowerを経由せず、同じcat用入力を与える。\(\beta=(1+\sqrt5)/2,\ q=1/\beta,\ r=-q\)、\(F=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)\) とすると \(M=F^2,\ q+q^2=1\)。

**一つの二側鎖。** 整数 \(n\) の各時刻に iid な確率 \(q\) のresetを置く。resetなら \(d_n=0\)、そうでなければ \(d_n=1-d_{n-1}\)。ほとんど確実に全時刻で直前のresetがあるから、この規則が二側定常鎖を一意に定める。0からの遷移は \((q,q^2)\)、1からは \((1,0)\)。二状態の詳細釣合い \(\pi_0 q^2=\pi_1\) より反転鎖も同じ遷移をもつ。

**面積測度の同定。** 収束する二つの級数を
\[
x_n=\sum_{j\ge0}d_{n+j}\beta^{-j-1},\qquad
u_n=\sum_{j\ge1}r^{j-1}d_{n-j},\qquad z_n=-u_n
\]
と置く。現在 \(d_n\) の条件下で、過去 \(u_n\) と未来 \(x_n\) は独立である。条件付き分布は下表の各区間で一様となる。

| 現在のdigit | \(x_n\) | \(u_n\) |
|---|---|---|
| 0 | \(I_0=[0,q]\) | \(U_0=[-1,\beta]\) |
| 1 | \(I_1=[q,1]\) | \(U_1=[-1,q]\) |

実際、\(x_n=q(d_n+x_{n+1})\)。\(I_0\) は \(qI_0,qI_1\) に分割され、長さ比は \(q,q^2\)。\(I_1=q(1+I_0)\)。反転鎖で \(u_n=d_{n-1}+ru_{n-1}\) を用いると、\(U_0\) は \(rU_0=[-1,q]\) と \(1+rU_1=[q,\beta]\) に分割され、同じ長さ比。\(U_1=rU_0\)。したがって区間一様分布はすべての条件付き再帰を満たす。\(k\) 回遡った末端値の影響はコンパクト範囲で一様に \(O(q^k)\) なのでこれらの分布解は一意で、表の分布が上の級数の法則そのものである。

線形写像
\[
H(x,z)=\frac{1}{\sqrt5}\big(\beta x-r z,\ x-z\big)
\]
は正則、\(H(1,1)=(1,0)\)、\(H\operatorname{diag}(\beta,r)=F H\)。また \((x_{n+1},z_{n+1})=(\beta x_n,r z_n)-d_n(1,1)\)。よって \(y_n=H(x_n,z_n)\bmod\mathbb Z^2\) は一つの軌道 \(y_{n+1}=F y_n\) である。表と条件付き独立性から \((x_n,z_n)\) の分布は二つの長方形の面積測度の混合。正則な \(H\) と格子商で押し出した分布はHaarに絶対連続であり、定常性から \(F\) 不変。\(F\) の非零整数周波数はすべて無限軌道をもち、Haarは \(F\)-エルゴード的である（不変 \(L^2\) 関数のFourier係数は軌道上一定）。ゆえに不変なRadon–Nikodym密度は定数、\(y_0\) はHaarである。従って \(X_i=b(y_{2i})\) の全同時分布は指定の \(b(M^iy_0)\) になる。

**同一空間での近似。** resetを二個ずつ束ね \(\xi_i=(R_{2i},R_{2i+1})\) とすると iid。固定 \(i,m\ge1\)（\(i\) は任意の整数でも同じ）で、区間 \([2i-2m,2i+2m+1]\) の左端直前に暫定digit 0を置いて有限鎖を再生する。最初の \(m\) 時刻にresetがあれば、中心の \([2i-m,2i+m]\) のdigitsは元鎖と完全に一致。その事象の補集合の確率は \((1-q)^m\)。この中央区間のdigitsで \(x_{2i},u_{2i}\) の級数を切ると尾は \(O(q^m)\)。\(H\) とトーラス上の \(b\) のLipschitz性から、得られる候補 \(V\) は \(\mathbb E|X_i-V|\le C(q^m+(1-q)^m)\) を満たす。\(X_i^{(m)}=\mathbb E[X_i\mid\xi_{i-m},\ldots,\xi_{i+m}]\) とすればJensenにより誤差はその2倍以下、平均0かつ \(|X_i^{(m)}|\le1\)。全 \(i,m\) は最初に構成した同一のreset列の上にあり、関数形は時刻に依存しない。shiftしたiid列を用いれば次節の前向き \(2m+1\) window表記に移せる。

## 3　有限記憶からGaussian近似

**独立増分定理の正確な入力。** 独立な中心化実変数 \(Z_1,\dots,Z_J\) について \(\tau>0\) が全 \(j\) で \(\mathbb E(|Z_j|^3 e^{|Z_j|/\tau})\le\tau\mathbb E Z_j^2\) を満たすとする。全列の積法則をもつコピーと、中心化した同分散の独立Gaussian列 \(G_j\) の結合が存在し、\(\Delta=\max_{1\le k\le J}|\sum_{j\le k}(Z_j-G_j)|,\ B^2=\sum_j\mathbb E Z_j^2\) に対して \(\mathbb E\exp(c_S\Delta/\tau)\le1+B/\tau\)。\(c_S>0\) は絶対定数。独立性は各列内に課す。Zaitsev が再掲した Sakhanenko の定理をこの形で照合した。原著の掲載情報は確認できたが、全文リンクは同誌の書誌ページに戻り、原著内の証明は確認していない。[Zaitsev, arXiv:math/0304373v1, 印刷108頁 Theorem 1, (1.1)](https://arxiv.org/pdf/math/0304373v1)　[Sakhanenko 原著書誌](https://www.mathnet.ru/eng/mt606)

**定数と分散ゼロ。** \(|Z|\le Dm\) なら \(\tau=C_Dm\) で成立。混合 \(A=m(t+vG)\), \(|t|,v\le D,\ v\ge0,\ \mathbb Et=0\)、条件付き \(G\) が標準正規の場合、\(0<u\le1/(1+D)\) で
\[
\mathbb E_G|t+vG|^3e^{u|t+vG|}\le C_D(t^2+v^2).
\]
\(|t+vG|^3\le4(|t|^3+v^3|G|^3)\) と \(e^{u|t+vG|}\le e\,e^{|G|}\) で従う。\(uC_D\le1\) を追加し \(\tau=m/u\) とすれば右辺の尺度は正確に \(\mathbb E A^2\)。小分散・稀な混合にも使える。分散ゼロの中心化変数はほとんど確実に0、必要に応じて両列から除き同じ位置へ戻せる。各分散 \(\le C_Dm^2\) のとき \(K=1+B/\tau\le1+C_D\sqrt J\)、\(a=\tau/c_S\)。\(x_0=a\log K\) でtail積分を分けると \(\mathbb E\Delta^2\le x_0^2+2a x_0+2a^2\)、従って \(\|\Delta\|_2\le C_D m\log(J+2)\)。

**windowと二段階の結合。** \(Z_i=f(\xi_i,\ldots,\xi_{i+2m})\)、\(|Z_i|\le C_b,\ \mathbb EZ_i=0\)。\(J=\lceil L/(6m)\rceil\)、各 \(6m\) ブロックの最初の \(2m\) innovationsを \(\eta_j\)、残る \(4m\) を \(\chi_j\) とする。第0ブロック中の各観測 \(2m\) 個の三群が読むindexの和集合は順に \([1,4m]\), \([2m+1,6m]\), \([4m+1,8m]\)（両端含む）。従ってブロック和は \(F_1(a,\chi)+C(\chi)+F_3(\chi,b)\), \(a=\eta_j,b=\eta_{j+1}\)。\(\lambda_1(a),\lambda_3(b)\) を \(\chi\) に関する平均とし、中央化した両端を \(L_a,R_b\) とする。固定 \(a,b\) で \(L_a,R_b\) は \(\chi\) の別々の半分に依存して共分散0。\(C\) の平均は0。

1. \(\ell(a)=\operatorname{Var}_\chi(C+R_a),\ v_0(a)=\operatorname{Var}_\chi(L_a+C+R_a),\ v(a,b)=\operatorname{Var}_\chi(L_a+C+R_b)\)。左端・中央の二次項は \(a\) のみ、右端・中央の項は \(b\) のみなので、展開して \(v(a,b)=v_0(a)-\ell(a)+\ell(b)\)。この引き算に現れる差の符号は問わない。全分散 \(\ell,v,v_0\) は \(O(C_b^2m^2)\)。
2. \(\eta\) 条件付きで、独立な補助 \(N(0,\ell(\eta_0))\) と各中心化ブロック \(Y_j=L_{\eta_j}+C+R_{\eta_{j+1}}\) が独立。前者を \(\Gamma_0\) と書く。Zaitsevを同一の \(\tau=C(C_b)m\) で適用する。累積時刻 \(Q_l=\ell(\eta_0)+\sum_{j<l}v(\eta_j,\eta_{j+1})\), \(T_l=\sum_{j<l}v_0(\eta_j)\) は定義から非減少、telescopingにより \(Q_l=T_l+\ell(\eta_l)\)。条件付きGaussian増分をその時刻上で独立Brownian bridgesにより補間し、末尾を標準運動で延長すると \(W\mid\eta\) はWiener。長さ0の区間は除く。第一段階の誤差は \(\|\max_l|\Gamma_0+\sum_{j<l}Y_j-W(Q_l)|\|_2\le C m\log(J+2)\)。条件付き正規tailとunion boundから \(\|\max_l|W(Q_l)-W(T_l)|\|_2\le C m\sqrt{\log(J+2)}\)。
3. \(A_j=W(T_{j+1})-W(T_j)+\mu(\eta_j)\), \(\mu=\lambda_1+\lambda_3\)。\(\eta\) 条件付き特性関数は \(\prod_j\exp(it_j\mu(\eta_j)-t_j^2v_0(\eta_j)/2)\)。iidな \(\eta_j\) で積分すると無条件にも積へ分解し、\(A_j\) はiid中心化。条件平均のずれの総和は \(\lambda_3(\eta_l)-\lambda_3(\eta_0)\)、境界は \(O(m)\)、\(\|\Gamma_0\|_2=O(m)\)。従ってブロック原和と \(\sum A_j\) の最大差も \(O(m\log(J+2))\)。
4. \(\gamma(r)=\operatorname{Cov}(Z_0,Z_r)=0\) for \(r>2m\)、\(\sigma_m^2=\gamma(0)+2\sum_{r=1}^{2m}\gamma(r)\)。隣接ブロックの共分散は条件付き独立性から \(\mathbb E\lambda_1(\eta)\lambda_3(\eta)\)。\(\mathbb Ev=\mathbb Ev_0\) より \(\operatorname{Var} A_j=\operatorname{Var} B_j+2\operatorname{Cov}(B_j,B_{j+1})\)（ここで \(B_j\) は一ブロック原和）。lag \(r\) のブロック内の組は \(6m-r\)、隣接の組は \(r\)。合成して \(\operatorname{Var}A_j=6m\sigma_m^2\)。\(\sigma_m^2\ge0,\ \sigma_m^2\le(4m+1)C_b^2\)。二段階目は上のGaussian混合条件により同じ \(m\) 尺度で適用できる。
5. 二段階目の同分散Gaussianを \(6m\) 格子での \(\sigma_m B\) の増分にし、同様に橋を補う。格子内は原和が \(6mC_b\) 以下、Brownian相当分散は \(O(m^2)\)。反射原理・union bound・tail積分で区間内最大の \(L^2\) 費用 \(O(m\sqrt{\log(J+2)})\)。最後の部分ブロックは同じ定常列で延長する。\(L<6m\) は \(\sum|Z_i|\le6mC_b,\ 2\sigma_m\sqrt L=O(m)\)。\(\sigma_m=0\) なら \(A_j=0\) a.s.、第一結合だけで格子上の誤差を評価できる。こうして全 \(L,m\ge1\) に \(C(C_b)m\log(2+L)\) を得る。

この再構成の背景にある CDKM18 (3.14) の分散境界、(3.18) の条件付き指数評価を比較した。固定 \(m,L\) での上の定数追跡はこの監査で行った。[CDKM, arXiv:1811.09094v1, §§3.3–3.4](https://arxiv.org/pdf/1811.09094v1)

**可測性と法則保存。** 一般のstandard Borel innovationsでは、条件付き独立増分列・対応Gaussian列の各積法則がBorel kernelになる。両周辺積法則を指定し、非負連続な指数費用の積分を \(1+C\sqrt{J+1}\) 以下とした \(\mathcal P(\mathbb R^{2(J+1)})\) の集合は \(\eta\) を含めてBorel graph、各切片は非空。解析的選択と固定した \(\eta\)-lawによる完備化でa.e. Borel versionを得る。さらに結合を第一周辺でdisintegrateし、元の実現上にGaussianだけを付け足す。この操作を二段階目の \(A\)-vectorでも行うので、一つの空間の誤差を足せる。\(W\mid\eta\) の周辺が標準運動であることは十分であり、元のブロックとの独立性は必要ない。特に§2の具体的なinnovationは有限アルファベットなので、有限 \(J,m\) の環境ごとに個別選択するだけでも可測性が従う。[El Karoui–Tan, arXiv:1310.3363v1, Theorem 2.23(ii), 14頁](https://arxiv.org/pdf/1310.3363v1)

## 4　指定catへの帰還と検算の範囲

有限windowの \(L^1\) 誤差と有界性から原和との最大 \(L^2\) 差は Minkowski により \(CL e^{-c_0m/2}\)。Haarで \(b(M^jy)\) と \(b(M^ky)\) は非対角で直交、対角で \(1/2\)。有界な二因子の差を各lagで評価すれば \(|\gamma_m(r)-\gamma_X(r)|\le C e^{-c_0m}\) だから \(|\sigma_m^2-1/2|\le C m e^{-c_0m}\)。分母 \(\sigma_m+1/\sqrt2\ge1/\sqrt2\) により標準偏差の差も同じ。したがって同じBrownianを再較正する費用は \(O(\sqrt L\,m e^{-c_0m})\)。\(m=\max(1,\lceil A\log(2+L)\rceil)\), \(A>4/c_0\) で、この2項と有限記憶の \(C m\log(2+L)\) の和は所要のlog二乗以内に収まる。

**この合成のLean検査。** `H2Path.finite_memory_log_assembly` は任意の実数 \(c>0,L\ge1\)、任意の下限 \(m_0\in\mathbb N\) に対し、ある整数 \(m\ge m_0\) が
\[
L e^{-cm/2}+m\log(2+L)+\sqrt L\,m e^{-cm}
\le (m_0+2+2/c)(1+\log(2+L))^2
\]
を満たすことを証明する。証明中 \(m=m_0+\lceil(2/c)(1+\log(2+L))\rceil\) を取る。この宣言の全仮定は上の範囲条件だけ。固定したLean 4.36.0・mathlib環境で最終ソースを直接読み込んだ終了コードは0、公理出力は `propext`, `Classical.choice`, `Quot.sound`。型・証明表示・公理出力は `logs/strong_declaration_direct.txt`。この結論は3項の決定論的評価であり、元の過程でその3項を与える強近似・結合・分散評価の構成は本宣言の射程外である。

モデルと同法則の有限vectorから始めた場合は、Haar初期値をその有限観測vector（周期版ならブロック和vector）で条件付けて戻す。標準Borelなトーラス上の正則条件付き法則は、投影と与えられた値が一致するファイバーにa.e. 集中する。§2の構成なら最初から \(y_0\) を保持し、Gaussianのgluingのみを行える。いずれも \(y_0\) から生成する全未来が元のcat法則。サイトごとに一組を独立にとり、slow初期状態とは積測度にする。clockは元の \((z_0,y)\) 条件付きlawを後から付加でき、指定の結合の全時刻・全testに共通のままである。

再実行は成果ディレクトリで `python -B checks/check_strong.py`。標準ライブラリのみを使用し、今回の出力を `checks/strong_results.json` に保存した。二次体の厳密演算で区間端点・枝長比・線形写像を検算。\(m=1,\dots,32\) の窓端・lag対数と、\(m=1\) の二種類のBernoulli重み、非線形関数・coboundary・定数で条件付き恒等式を全端点で照合した。例えば非線形例で \(\Pr(\xi=1)=1/31\) のとき \(\sigma_m^2=109920/923521,\ \operatorname{Var}A_j=659520/923521\)。coboundary例では双方0である。これらは有限の反対検査。一般の中心結論は本文の再構成と上記既知定理に依存し、強近似の実現を数値サンプリングしたものではない。
