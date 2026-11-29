# 空間的に非一様な `legalInitial` の存在

任意のピン止め強度 \(\omega>0\) に対し、以下の確率法則 \(\mathrm{laws}=(\mu_n)_{n\ge0}\) と空間確率測度 \(\rho\) が元の `legalInitial ω laws ρ` を満たす。各サイトの運動量は中心化され、共分散行列はその場所の温度に単位行列を掛けたものになる。

## 温度と格子エネルギー

\([0,1)\) 上で \(T(x)=3/2\)（\(0\le x<1/2\)）、\(T(x)=1/2\)（\(1/2\le x<1\)）とし、\(\mathbb R\) 上の測度を
\[
\rho(A)=\int_{A\cap[0,1)}T(x)\,dx
\]
と定める。左右の半区間の質量は \(3/4\) と \(1/4\) であるから、\(\rho([0,1))=1\) であり、空間分布は非一様である。周期的な観測でも違いが見える。実際、
\(\int\sin(2\pi x)\,d\rho=(3/2)(1/\pi)+(1/2)(-1/\pi)=1/\pi\) である。

元模型の \(N=\mathrm{size}(n)=n+3\) 個のサイト \(i=0,\ldots,N-1\) に対し、
\(I_i=[i/N,(i+1)/N)\)、\(e_i=N\rho(I_i)\) とする。半開区間は \([0,1)\) を分割するので、\(\sum_i e_i=N\)。また \(1/2\le e_i\le3/2\) である。奇数 \(N\) で温度境界がセル内に入る場合も、この定義はセルの両側の寄与を正確に含む。

## 遅い状態、Haar 座標、共通時計

各サイト \(i\)、各成分 \(d\in\{0,1\}\) で独立な対称符号 \(\xi_{i,d}\in\{-1,1\}\) を取り、
\[
q_{i,d}=0,\qquad p_{i,d}=\sqrt{e_i}\,\xi_{i,d}.
\]
すると \(\mathbb E[p_i]=0\)、\(\mathrm{Cov}(p_i)=e_i I_2\) である。`energyAt` のばね項とピン止め項は \(q=0\) で消え、各標本で
\[
E_i(q,p)=\tfrac12\sum_{d=0}^1p_{i,d}^2=e_i,\qquad E(q,p)=N .
\]
次に、遅い状態と独立に、全 \(2N\) 個の速い座標 \(y_{i,d}\) を \([0,1)\) の正規化 Lebesgue 測度で独立に選び、共通時計を \(\sigma=0\) とする。これが元の `Sample n` 上の法則 \(\mu_n\) である。時計と全 fast 座標はほとんど確実に指定された基本区間に属する。遅い状態の任意の可測集合 \(A\) と元の条件 \(0\le a_{i,d}\le b_{i,d}\le1\) について、積測度から
\[
\mu_n\{(q,p)\in A,\ y_{i,d}\in[a_{i,d},b_{i,d})\ \text{for all }i,d\}
=\mu_n\{(q,p)\in A\}\prod_{i,d}(b_{i,d}-a_{i,d})
\]
が成立する。これは `independentHaarRectangles` の等式である。

## 経験的エネルギーの平均と分散

連続な周期関数 \(\varphi\) に対して、各標本の `observe` は同じ確定値
\[
Y_n(\varphi)=\frac1N\sum_i e_i\varphi(i/N)=\sum_i\rho(I_i)\varphi(i/N)
\]
となる。\(\varphi\) の \([0,1]\) 上の連続度を \(m_\varphi(h)=\sup_{x,y\in[0,1],\ |x-y|\le h}|\varphi(x)-\varphi(y)|\) とすると、
\[
\left|Y_n(\varphi)-\int\varphi\,d\rho\right|
\le \sum_i\int_{I_i}m_\varphi(1/N)\,d\rho=m_\varphi(1/N)\longrightarrow 0.
\]
コンパクト区間上の一様連続性を使った。これで `initialMean` の要件が従う。各標本で \(Y_n(\varphi)\) が同じなので `initialVar` は全 \(n\) で厳密にゼロであり、`smoothUnitBall` 上でも一様である。その欄には \(m=0,n_0=0\) を選べる。

## 全てのエネルギー双対単位汎関数の第四モーメント

\(a=(a^q,a^p)\) を、全状態 \(z\) で \(\mathrm{linearEval}(a,z)^2\le 2E(z)\) を満たす任意の係数とする。試験状態 \(z=(0,a^p)\) を代入し \(S=\sum_{i,d}(a^p_{i,d})^2\) と置くと、\(S^2\le S\) より \(0\le S\le1\) が従う。これは `fourthMoment` の元の双対条件だけから得られる。

\(c_{i,d}=a^p_{i,d}\sqrt{e_i}\) と置く。初期状態での \(\mathrm{linearEval}\) は \(\sum_{i,d}c_{i,d}\xi_{i,d}\) である。添字対を \(k\) でまとめると、符号の独立性と対称性により、展開した四乗の期待値には各添字が偶数回現れる項だけが残る。従って
\[
\mathbb E\left|\sum_k c_k\xi_k\right|^4
=\sum_k c_k^4+6\sum_{k<l}c_k^2c_l^2
=3\left(\sum_k c_k^2\right)^2-2\sum_k c_k^4
\le 3\left(\tfrac32 S\right)^2\le\tfrac{27}{4}.
\]
この評価は \(n\)、\(a\)、\(\omega\) に共通である。従って `fourthMoment` の定数には \(K=27/4\) を取れる。

以上で元の `legalInitial` の全ての欄に証人が得られた。局所運動量の共分散と局所エネルギーの両方が場所に依存する初期法であり、正確な全エネルギー殻、元の Haar 法則、全 \(n\) に共通の第四モーメント定数を同時に満たす。
