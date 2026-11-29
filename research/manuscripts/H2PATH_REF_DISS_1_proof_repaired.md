# H2PATH-REF-DISS-1
## 二次散逸・平均応答・旧H2a非依存のdynamic LLN

**最上位判定：H2a-Independent Cat Dynamic LLN via PC — DEPENDENT ON PC.**

reference SDE側の定理は、このノートで二次generator、散逸、有限rank第四moment評価、縮約二次moment方程式、FDR、equipartition、Fourierテスト、通常のItô計算から導く。旧cat H2a、H2V、H2W、H2B、旧cat heat theoremを入力にしない。

catへの輸送だけに、H2PATH_GAUGE_1_proof.md §7 のPCを継承する。PCの強近似構成そのものは今回再認証しない。新規性、第三者による独立検証、形式証明器による認証は主張しない。

---

## 0. 原文と依存関係の監査

参照原文：Canestrari–Liverani–Olla, *Heat equation from a deterministic dynamics*, arXiv:2310.13338v4 (18 May 2026; manuscript date 19 May 2026).

- https://arxiv.org/pdf/2310.13338v4
- 印刷頁12：(3.3) current規約、(3.4) continuity。
- 印刷頁16：(4.1) generator。
- 印刷頁33–34：Lemma 5.2 / Proposition 5.3、FDRの構成。
- 印刷頁34–39：Proposition 5.4、Proposition 5.5、Lemma 5.6、縮約二次momentとFourier表示。
- 印刷頁40–41：Proposition 5.7、equipartition。
- 印刷頁59：Appendix F、Green関数と拡散係数。

上記表示式はPDFページ画像でも確認した。本ノートは公刊主定理をreference LLNの代用にしない。本文が平均energyの結果とLLNを区別していることも確認した。

**表示式の移植禁止：** reference generatorに直接作用させると、本ノートのcurrent規約ではFDRのcoboundaryは `+ G_c F_x` である。source (5.8) の印字を転記しない。またreference covarianceの4×4系を解く分母は `(a-b)^2+2c^2(a+b)` である。source (5.18) の表示multiplierを `gamma -> c` と置換しない。以下は双方とも独立の代数計算を与える。

継承PCの確認範囲：前ノート§§3–7はgauge、有限horizon coupling、補間、phase、比較誤差を構成し、H2aは§10の極限同定で初めて使用される。前ノート§7自体は比較誤差の消失域をalpha>4と明記する。したがって旧H2aはPCの依存先ではない。ただしPCの真偽そのものの再検証とは区別する。

依存グラフ：

```
reference SDE + energy shell + IC4-dir
   -> quadratic matrix generator -> HS dissipation + rank-four estimate
   -> Brownian-generated variance O(K4/N)

reference SDE + energy shell
   -> exact conditional Dynkin
   -> contracted second moments + Fourier resolvent
   -> integrated local equilibrium + equipartition + FDR
   -> shell-uniform mean response O_T(1/N)

mean response + IC3 + initial expected profile
   + Brownian-generated variance
   -> reference fixed-time LLN

reference FDR martingale + IC4-dir
   -> reference C-tightness
   + reference fixed-time LLN
   -> reference dynamic LLN

reference dynamic LLN + inherited law-preserving PC
   -> cat dynamic LLN (no old cat H2a)
```

---

## 1. 模型・仮定・記号規約

周期N-site鎖で、q_x,p_xはR^2、pinningはomega>0、c>0は固定する。定数はcの任意の正のcompact区間で一様だが、c→0に一様とは主張しない。cat値はc=1/4である。

Let

\[
K_0=-\Delta_{\mathbb Z_N}+\omega^2I_N,\quad
K=K_0\otimes I_2,\quad H=\operatorname{diag}(K,I_{2N}).
\]

The reference process is

\[
dq_x=p_x\,ds,\qquad
dp_x=-(Kq)_x\,ds+\sqrt{2c}\,Jp_x\circ dB_x(s),
\quad J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\]

Itô形のmomentum driftには `-c p_x` が入り、generatorは次である。

\[
G_c=A+c\sum_x X_x^2,\qquad X_x=Jp_x\cdot\partial_{p_x}.
\]

局所energyと総energyは次とする。

\[
e_x=\tfrac12|p_x|^2+\tfrac12|q_x-q_{x-1}|^2
 +\tfrac{\omega^2}{2}|q_x|^2,\qquad E_N=\sum_xe_x=N.
\]

初期条件：

1. slow初期lawはenergy shell上にある。
2. 初期期待経験測度はE_0へ弱収束する。
3. ある整数m0について、eta_N = sup_{||psi||_{C^{m0}}<=1} Var(Y_N,0(psi)) → 0。
4. w0=H^{1/2}z0に対し、
   `sup_N sup_{|v|=1} E|v^T w0|^4 <= K4`.
5. reference Brownian vectorはz0から独立。

slow lawのGaussian性、定常性、等方性、site独立性、Gibbs構造は仮定しない。確率積分はz0と現在時刻までのreference Brownian経路が生成するfiltrationの通常の完備化で行う。cat coupling変数や任意clock情報はこのfiltrationに加えない。

分散恒等式は実observableに対して書く。以下の複素Fourier testは実条件付き平均の複素線形拡張を意味し、内積規約を無断で変更するものではない。

以下の周期添字公式はN>=3について書く。有限個の小さいNは不等式の定数へ吸収できる。漸近主張はN→∞についてである。

---

## 2. 二次行列generator

energy座標w=H^{1/2}zでは、

\[
dw=\mathbb A w\,ds+\sqrt{2c}\sum_x\mathbb J_xw\circ dB_x,
\quad
\mathbb A=\begin{pmatrix}0&K^{1/2}\\-K^{1/2}&0\end{pmatrix}.
\]

AとJ_xは反対称で、rank(J_x)=2である。実対称行列Bに対して、

\[
F_B(w)=\tfrac12w^TBw,\qquad [B,L]=BL-LB.
\]

Direct differentiation gives
直接微分すると、
\[
X_xF_B=\tfrac12w^T(B\mathbb J_x-\mathbb J_xB)w
       =F_{[B,\mathbb J_x]}.
\]

Similarly,

同様に、
G_cF_B=F_{\mathscr L_2B},\qquad
\mathscr L_2B=[B,\mathbb A]+c\sum_x[[B,\mathbb J_x],\mathbb J_x].
\tag{QG}
\]

二次多項式の空間はgeneratorで不変である。B_s=e^{s L_2}Bと置く。有限次元backward equation、またはF_{B_{tau-s}}(w_s)へのItô公式から、

\[
E_B[F_B(w_s)\mid w_0=w]=F_{B_s}(w).
\tag{QSG}
\]

これはreferenceのexact generatorの計算であり、deterministic-to-stochastic transfer定理は使っていない。

---

## 3. Hilbert–Schmidt散逸

反対称行列Lに対し、T_L:B→[B,L]は実HS内積で反対称な作用素である。traceの循環性から、

\[
\langle C,[B,L]\rangle_{HS}=-\langle[C,L],B\rangle_{HS}.
\]

Therefore
従って、
\[
\langle B,[B,\mathbb A]\rangle=0,\qquad
\langle B,[[B,\mathbb J_x],\mathbb J_x]\rangle
=-\|[B,\mathbb J_x]\|_{HS}^2.
\]

これにより、

\[
\frac{d}{ds}\|B_s\|_{\mathrm{HS}}^2
=-2c\sum_x\|[B_s,\mathbb J_x]\|_{\mathrm{HS}}^2.
\tag{DS}
\]

および、

\[
\|B_\tau\|_{\mathrm{HS}}^2
+2c\int_0^\tau\sum_x\|[B_s,\mathbb J_x]\|_{\mathrm{HS}}^2\,ds
=\|B\|_{\mathrm{HS}}^2.
\tag{DSI}
\]

ここで得たのは時間積分された散逸恒等式であり、全spaceのspectral gapではない。B=Iは不変で、散逸はexactにゼロである。

---

## 4. 第四moment envelopeと固定rank

referenceの線形flowはenergy座標で直交的である。各Brownian経路に対する基本解O_sについて、Stratonovichの積公式からO_s^TO_s=Iが従う。O_sはBrownian経路だけの関数であり、w0から独立である。

従って、

\[
\sup_{s\ge0}\sup_{|v|=1}E|v^Tw_s|^4\le K_4.
\tag{M4}
\]

対称行列Cの固有値をlambda_i、正規直交固有vectorをv_iとする。Cauchy–Schwarzから、

\[
E|F_C(w_s)|^2
\le\tfrac14\sum_{i,j}|\lambda_i\lambda_j|
   (E|v_i^Tw_s|^4E|v_j^Tw_s|^4)^{1/2}
\le\tfrac{K_4}{4}\|C\|_*^2.
\]
従って、
Hence

\[
E|F_C(w_s)|^2\le\tfrac{K_4}{4}\operatorname{rank}(C)\|C\|_{HS}^2.
\tag{FR}
\]

rank(BJ_x-J_xB)<=4なので、

\[
E|F_{[B,\mathbb J_x]}(w_s)|^2
\le K_4\|[B,\mathbb J_x]\|_{HS}^2.
\tag{FR4}
\]

これは指定された初期lawで平均した評価である。全deterministic w0に同じ条件付き第四moment定数を課してはいない。

---

## 5. Brownianが生成する分散

microscopic終端時刻tauを固定する。

\[
M_s^{(\tau)}=F_{B_{\tau-s}}(w_s),\qquad 0\le s\le\tau
\]

はreference filtration上の二乗可積分martingaleである。QGによりdriftが消え、

\[
dM_s^{(\tau)}=\sqrt{2c}\sum_xF_{[B_{\tau-s},\mathbb J_x]}(w_s)dB_x(s).
\]

Its endpoints are
両端は、
\[
M_\tau=F_B(w_\tau),\qquad
M_0=F_{B_\tau}(w_0)=E[F_B(w_\tau)\mid w_0].
\]

Itô等長性、FR4、DSIを組み合わせると、

\[
\boxed{
E|F_B(w_\tau)-E(F_B(w_\tau)\mid w_0)|^2
\le K_4(\|B\|_{HS}^2-\|B_\tau\|_{HS}^2).
}
\tag{NV}
\]

経験energy testについてe_x=F_{P_x}(w)と書く。ここで、

\[
P_x\ge0,\quad\sum_xP_x=I,\quad\operatorname{rank}P_x\le6.
\]

kinetic項のrankは2、pinning項とbond項はそれぞれrankを高々2ずつ追加する。H^{-1/2}による合同変換はrankを増やさない。P_x<=Iは各P_xの非負性と総和Iから従う。

次を定義する。

\[
B_{\varphi,N}=N^{-1}\sum_x\varphi(x/N)P_x.
\]

すると、

\[
\|B_{\varphi,N}\|_{op}\le\|\varphi\|_\infty/N,\qquad
\|B_{\varphi,N}\|_{HS}^2\le4\|\varphi\|_\infty^2/N.
\]

Thus
従って、
\[
\boxed{
\sup_{\tau\ge0}E\operatorname{Var}_B(F_{B_{\varphi,N}}(w_\tau)\mid w_0)
\le\frac{4K_4}{N}\|\varphi\|_\infty^2.
}
\tag{NV-E}
\]

sup_tauと期待値を交換していない。M^{(tau)}は終端時刻ごとに異なるmartingaleである。phi=1ではB=I/Nとなり、分散はexactにゼロである。

---

## 6. Exact FDRと条件付きDynkin公式

r_x=q_{x+1}-q_xとし、

\[
j_x=-p_x\cdot r_x,\quad
u_x=|p_x|^2-\omega^2|q_x|^2+r_x\cdot r_{x-1},
\]

\[
F_x=\frac1{2c}r_x\cdot(p_{x+1}+p_x)+\frac14|r_x|^2.
\]



直接微分すると、

\[
AF_x=\frac1{2c}(u_{x+1}-u_x)+\frac12r_x\cdot(p_{x+1}-p_x),
\]

\[
cSF_x=-\frac12r_x\cdot(p_{x+1}+p_x).
\]

Therefore
従って、
\[
\boxed{j_x=-\frac1{2c}\nabla u_x+G_cF_x.}
\tag{FDR}
\]

energyの連続の式もexactである。

\[
de_x=(j_{x-1}-j_x)ds.
\]

特にe_xには直接のBrownian微分項が現れない。

energy shell上の任意の固定初期状態z0に条件付けると、全quadratic Qについて、

\[
\int_s^t E_B[G_cQ(z(N^2u))\mid z_0]du
=\frac{E_BQ(z(N^2t))-E_BQ(z(N^2s))}{N^2}.
\tag{DY}
\]

DYにはepsilon、cat block defect、standard-family条件は入らない。

---

## 7. 縮約二次moment系

この節以降の平均応答は、energy shell上の全deterministic初期状態に一様に評価する。ここではIC4-dirを使わない。

microscopic時刻rにおけるN×N行列を次で定義する。

\[
C^q_{xy}=E_B[q_x\cdot q_y],\quad
C^{qp}_{xy}=E_B[q_x\cdot p_y],\quad
C^{pq}_{xy}=E_B[p_x\cdot q_y],\quad
C^p_{xy}=E_B[p_x\cdot p_y].
\]

これらは中心化していない二次momentであり、4N×4Nのfull covarianceではない。

同一siteのfullな2×2 pp-block Vには、noiseが次のように作用する。

\[
-2cV+2cJVJ^T,
\]

これは一般にはゼロでも単純なscalar対角抽出でもない。内部R^2成分のtraceを取った後だけゼロになる。異なるsiteでは二次変分項がなく、-2c C^p_{xy}が残る。従って縮約系はexactに、

\[
\begin{split}
\dot C^q&=C^{qp}+C^{pq},\\
\dot C^{qp}&=C^p-C^qK_0-cC^{qp},\\
\dot C^{pq}&=C^p-K_0C^q-cC^{pq},\\
\dot C^p&=-K_0C^{qp}-C^{pq}K_0-2cC^p+2c\operatorname{Diag}C^p.
\end{split}
\tag{CV}
\]

The 2N-by-2N matrix
2N×2N行列
\[
C(r)=\begin{pmatrix}C^q&C^{qp}\\C^{pq}&C^p\end{pmatrix}
\]

は半正定値である。内部二成分から作ったGram outer productの和の期待値だからである。pinningと総energyから、

\[
\operatorname{Tr}C(r)\le C_\omega N.
\tag{TRACE}
\]

この評価は、energy shell上の任意の初期lawに一様である。

---

## 8. 時間積分covariance残差とexact Fourier解

macroscopic区間[s,t]に対して、

\[
S=\int_s^t C(N^2u)du,
\quad R=\frac{C(N^2s)-C(N^2t)}{N^2}.
\]

Then
と置く。すると、
\[
R=\mathcal D_cS+S\mathcal D_c^T-2c\Xi(S^p),\quad
\mathcal D_c=\begin{pmatrix}0&-I\\K_0&cI\end{pmatrix},
\quad\Xi(P)=\begin{pmatrix}0&0\\0&\operatorname{Diag}P\end{pmatrix}.
\tag{IR}
\]

TRACEから核norm評価を得る。

\[
\|R\|_*\le C_\omega/N.
\tag{RES}
\]

各subblockも定数倍の範囲で同じ評価を満たす。

U_{xj}=N^{-1/2}exp(2pi i jx/N)、hat A=U^*AUとする。

\[
a=v_j=\omega^2+4\sin^2(\pi j/N),\qquad b=v_{j'}.
\]

固定したj,j'について、

\[
Q=\widehat S^q_{jj'},\quad P=\widehat S^p_{jj'},\quad
C=\widehat S^{qp}_{jj'},\quad D=\widehat S^{pq}_{jj'},\quad
F=\widehat{\operatorname{Diag}S^p}_{jj'}.
\]

四つのresidual成分をr0,r1,r2,r3と略記すると、IRは次のscalar線形系になる。

\[
\begin{split}
r_0&=-C-D,\\
r_1&=bQ+cC-P,\\
r_2&=aQ+cD-P,\\
r_3&=aC+bD+2cP-2cF.
\end{split}
\tag{4SYS}
\]

Eliminating C,D,P gives
C,D,Pを消去すると、
\[
\boxed{
Q=\frac{4c^2}{\Delta_c(a,b)}F+\mathcal B_{jj'},
\quad\Delta_c(a,b)=(a-b)^2+2c^2(a+b),
}
\tag{QRES}
\]

where exactly
ここで残差はexactに、
\[
\mathcal B_{jj'}=
\frac{c(a+b+2c^2)r_0+(2c^2+b-a)r_1
 +(2c^2+a-b)r_2+2cr_3}{\Delta_c(a,b)}.
\tag{BRES}
\]

a,bは[omega^2,omega^2+4]に属するので、

\[
\Delta_c(a,b)\ge4c^2\omega^2>0.
\]

各係数と必要な微分はNに一様有界であり、cの正のcompact区間でも一様である。

任意行列Aとcyclic diagonal ellについて、

\[
\sum_j|A_{j,j+\ell}|\le\|A\|_*.
\tag{DIAG}
\]

証明：trace pairingがこの絶対値和になるよう、位相付き巡回置換unitaryを選ぶ。核normとoperator normの双対性を使えばよい。ここに余分なdimension factorは入らない。

RES、DIAG、BRESから、

\[
\boxed{\sup_\ell\sum_j|\mathcal B_{j,j+\ell}|\le C_{c,\omega}/N.}
\tag{BR}
\]

---

## 9. 重み付きlocal equilibriumの必要評価を全項導く

滑らかな周期weight thetaに対して、

\[
\theta^{N}_\ell=N^{-1}\sum_x\theta(x/N)e^{-2\pi i\ell x/N}.
\]

|ell|_Nは最小絶対値の整数代表とする。絶対収束Fourier級数のaliasingから、

\[
\sum_\ell(1+|\ell|_N)|\theta^N_\ell|
\le\sum_{n\in\mathbb Z}(1+|n|)|\widehat\theta(n)|
\le C\|\theta\|_{C^3}.
\tag{WEIGHT}
\]

a0,b0は{0,1}の元とする。

\[
\mathcal Q_{a_0,b_0}(\theta)
=\frac1N\sum_x\theta(x/N)S^q_{x+a_0,x-b_0}.
\]

Fourier反転からexactに、

\[
\mathcal Q_{a_0,b_0}(\theta)
=\frac1N\sum_{\ell,j}\theta^N_\ell
 e^{i\theta_j a_0+i\theta_{j+\ell}b_0}
 \widehat S^q_{j,j+\ell},\quad\theta_j=2\pi j/N.
\tag{WINV}
\]
また、
Also

\[
f_\ell:=\widehat{\operatorname{Diag}S^p}_{j,j+\ell}
=\frac1N\sum_yS^p_{yy}e^{i\theta_\ell y},
\qquad |f_\ell|\le2(t-s).
\tag{FBOUND}
\]
次を定義する。
Define

\[
H_{a_0,b_0,N}(\ell)=\frac1N\sum_j
 e^{i\theta_j a_0+i\theta_{j+\ell}b_0}
 \frac{4c^2}{\Delta_c(v_j,v_{j+\ell})}.
\]
ell=0では、
At ell=0,

\[
H_{a_0,b_0,N}(0)=g_N(a_0+b_0),\qquad
g_N(d)=\frac1N\sum_j\frac{e^{i\theta_jd}}{v_j}.
\]

multiplier 4c^2/Deltaは(a,b)のcompact領域でLipschitzであり、|v_{j+ell}-v_j|<=C|ell|_N/Nである。位相差も同じ上界を持つ。従って、

\[
|H_{a_0,b_0,N}(\ell)-g_N(a_0+b_0)|
\le C_{c,\omega}|\ell|_N/N.
\tag{HLIP}
\]

WINVへQRESを代入する。main項の差はHLIP、FBOUND、WEIGHTで制御する。残差はBRと前因子1/Nで制御する。その結果、

\[
\boxed{
\begin{aligned}
&\left|\frac1N\sum_x\theta(x/N)
 \int_s^t E_B[q_{x+a_0}\cdot q_{x-b_0}
       -g_N(a_0+b_0)|p_x|^2](N^2u)du\right|\\
&\hspace{12mm}\le C_{c,\omega}\|\theta\|_{C^3}
 \left(\frac{t-s}{N}+\frac1{N^2}\right).
\end{aligned}}
\tag{LE}
\]

この評価はshell上の全deterministic初期状態、全区間[s,t]に一様である。時間積分された二次momentのreplacementであり、full local Gaussianityは主張していない。

---

## 10. Green関数と拡散係数

次を置く。

\[
\rho=\frac{\omega^2+2-\omega\sqrt{\omega^2+4}}2\in(0,1),
\quad g_\infty(j)=\frac{\rho^{|j|}}{\omega\sqrt{\omega^2+4}}.
\]

二階差分方程式を直接解くと、

\[
(\omega^2-\Delta)g_\infty=\delta_0.
\]

周期化によりg_N(j)=sum_{m in Z}g_infinity(j+mN)となる。固定|j|<=2では、

\[
|g_N(j)-g_\infty(j)|\le C_\omega\rho^{N-2}.
\tag{GP}
\]

Expand
次を展開する。
\[
r_x\cdot r_{x-1}
=q_{x+1}\cdot q_x-q_{x+1}\cdot q_{x-1}
-|q_x|^2+q_x\cdot q_{x-1}.
\]

LEを四つの項へ適用すると、u_xはD_N |p_x|^2へ置換される。ここで、

\[
D_N=1-\omega^2g_N(0)+2g_N(1)-g_N(2)-g_N(0)
=1-\omega^2[g_N(0)+g_N(1)].
\]

最後の等式はsite 1におけるGreen方程式である。無限体積の明示式を代入すると、

\[
\boxed{
D=1-\omega^2[g_\infty(0)+g_\infty(1)]
=\frac{2}{\omega^2+2+\omega\sqrt{\omega^2+4}}.
}
\tag{D}
\]

Dはcに依存しない。輸送係数のc依存はFDRのgradient係数1/(2c)から入る。

---

## 11. Equipartition恒等式と評価

次を定義する。

\[
H_x^{(c)}=q_x\cdot p_x+\tfrac c2|q_x|^2,\qquad
Q_x=q_{x-1}\cdot(q_x-q_{x-1}).
\]

generatorを直接作用させると、

\[
G_cH_x^{(c)}=|p_x|^2-\omega^2|q_x|^2+q_x\cdot(r_x-r_{x-1}).
\]

従って、

\[
\boxed{2|p_x|^2-2e_x=-\nabla Q_x+G_cH_x^{(c)}.}
\tag{EQI}
\]

shell上でsum_x(|Q_x|+|H_x^{(c)}|)<=CNである。EQIにtheta_x/Nを掛け、macroscopic時間で積分する。generator項にDY、gradient項に部分和公式を使うと、

\[
\boxed{
\left|\frac1N\sum_x\theta_x\int_s^tE_B[|p_x|^2-e_x](N^2u)du\right|
\le C\left(\frac{t-s}{N}\|\theta\|_{C^1}
 +\frac{\|\theta\|_\infty}{N^2}\right).
}
\tag{EQ}
\]

endpointはO(N)の和に1/N^3を掛けた量であり、1/Nを掛けた量ではない。

---

## 12. Energy shell上で一様なreference近似熱方程式

次を定義する。

\[
y_N^{z_0}(t,\varphi)=E_B[Y_{N,t}(\varphi)\mid z_0].
\]

Continuity and FDR imply
continuityとFDRから、
\[
\begin{split}
y(t,\varphi)-y(s,\varphi)
={}&\frac1{2cN}\sum_x(N^2\Delta\varphi)_x
      \int_s^tE_B[u_x(N^2u)]du\\
&+\frac{E_B\mathcal B_{\varphi,N}(N^2t)
       -E_B\mathcal B_{\varphi,N}(N^2s)}{N^2},
\end{split}
\tag{AH0}
\]

a_x=N(phi_{x+1}-phi_x)、B_phi=sum_x a_xF_xである。endpointはC||phi||C1/N以下となる。また、

\[
\|N^2\Delta\varphi-\varphi''\|_\infty\le C\|\varphi\|_{C^3}/N,
\quad\sum_x|u_x|\le CN.
\]

theta=phi''に対するLE、D、EQを順に使うと、

\[
\boxed{
\left|y(t,\varphi)-y(s,\varphi)-\kappa\int_s^t y(u,\varphi'')du\right|
\le\frac{C_{c,\omega}(1+t-s)}{N}\|\varphi\|_{C^5},
\quad\kappa=\frac D{2c}.
}
\tag{AH}
\]

指数的に小さい(t-s)rho^{N-2}も表示上界へ吸収した。全初期shell状態に一様である。区間[s,t]はresidual R=C(s)-C(t)で直接扱い、restartability定理は必要としない。

s=0や非常に短い区間を含め、初期microscopic layerとendpointをAHに残している。pointwiseなlocal equilibriumは仮定していない。

---

## 13. 時間分割による誤差累積を避けた一様平均応答

kは整数、psi_k(u)=exp(2pi iku)、lambda_k=4pi^2 kappa k^2とする。AHから、

\[
y_k(t)=y_k(0)-\lambda_k\int_0^t y_k(u)du+E_k(t),
\quad E_k(0)=0,
\]

\[
\sup_{t\le T}|E_k(t)|\le C_T(1+|k|)^5/N.
\tag{EK}
\]

このVolterra方程式のexact解は、

\[
y_k(t)-e^{-\lambda_kt}y_k(0)
=E_k(t)-\lambda_k\int_0^t e^{-\lambda_k(t-u)}E_k(u)du.
\tag{VOL}
\]

k!=0では畳み込みkernelの総massが高々1なので、右辺は2 sup|E_k|以下となる。k=0は総mass保存により差がexactにゼロである。

phiがC^7に属するとき、

\[
\sum_{k\in\mathbb Z}(1+|k|)^5|\widehat\varphi(k)|\le C\|\varphi\|_{C^7}.
\]

Fourier級数は絶対収束し、energy非負性から期待値と和を交換できる。VOLを足すと、

\[
\boxed{
\sup_{z_0:E_N(z_0)=N}\sup_{t\le T}
\left|E_B[Y_{N,t}(\varphi)\mid z_0]
       -Y_{N,0}^{z_0}(e^{\kappa t\partial_u^2}\varphi)\right|
\le\frac{C_{T,c,\omega}}N\|\varphi\|_{C^7}.
}
\tag{MR-unif}
\]

要求された初期lawに対するL2平均応答より強い評価である。特に、

\[
r_N(T,\varphi)^2\le C_{T,c,\omega}^2\|\varphi\|_{C^7}^2/N^2.
\tag{MR}
\]

backward heat test e^{kappa(T-u)partial^2}はVOLの指数kernelとして各Fourier mode上でexactに扱っている。細かな時間partitionごとにO(1/N)の誤差を加算してはいない。

実phiについて、行列表示では次も従う。

\[
N\|e^{N^2t\mathscr L_2}B_{\varphi,N}
       -B_{e^{\kappa t\partial^2}\varphi,N}\|_{op}
\le C_T\|\varphi\|_{C^7}/N,
\]

|w|^2=2N上の|F_D(w)|のsupremumがN||D||opだからである。このoperator評価は新たな前提ではなく帰結である。

---

## 14. Reference分散と固定時刻LLN

P_t=e^{kappa t partial^2}とする。全分散公式、NV-E、MRから、

\[
\boxed{
\sup_{t\le T}\operatorname{Var}\bar Y_{N,t}(\varphi)
\le\frac{4K_4}N\|\varphi\|_\infty^2
 +2\eta_N\|\varphi\|_{C^{m_0}}^2
 +\frac{2C_T^2}{N^2}\|\varphi\|_{C^7}^2.
}
\tag{REF-V}
\]

heat semigroupは各C^m normで縮小的である。MRはIC4なしで証明したので、初期状態ごとに適用してから平均できる。NV-Eでは初期lawで平均した後にだけIC4を使用しており、個々のDirac状態へdirectional第四moment定数を課していない。

初期期待profileの誤差を、

\[
\chi_N(T,\varphi)=\sup_{t\le T}
\left|E Y_{N,0}(P_t\varphi)-\mathcal E_0(P_t\varphi)\right|.
\]

{P_t phi:0<=t<=T}はC(T)でcompactである。初期期待測度は確率測度で弱収束するため、このcompact test族を有限近似すればchi_N→0が従う。chi_Nのrateは仮定しない。

従って、

\[
\sup_{t\le T}|E\bar Y_{N,t}(\varphi)-\mathcal E_0(P_t\varphi)|
\le\chi_N(T,\varphi)+C_T\|\varphi\|_{C^7}/N.
\]

REF-Vと合わせると、E_t(phi)=E_0(P_t phi)への固定時刻L2収束、およびuniform marginal L2収束を得る。c=1/4では、

\[
\partial_t\mathcal E=2D\partial_u^2\mathcal E.
\]

---

## 15. Reference C-tightness：別のmartingaleを用いる

固定したsmooth phiに対してa_x=N(phi_{x+1}-phi_x)、B_phi=sum a_xF_x、U_phi=sum a_x grad u_xとする。energy評価と部分和公式から、

\[
|B_\varphi|\le CN\|\varphi\|_{C^1},\qquad
|U_\varphi|\le C\|\varphi\|_{C^2}.
\]

局所微分は、

\[
X_xB_\varphi=\frac1{2c}(a_xr_x+a_{x-1}r_{x-1})\cdot Jp_x,
\]

従って、

\[
\sum_x|X_xB_\varphi|^2\le C_c\|\varphi\|_{C^1}^2\sum_xe_x^2.
\tag{LOCAL}
\]

各P_xはrank<=6、核norm<=6なので、M4とFRから全時刻でEe_x^2<=9K4である。よって、

\[
M_{N,\varphi}(t)=\frac{\sqrt{2c}}{N^2}\sum_x
\int_0^{N^2t}X_xB_\varphi(z(r))dB_x(r)
\]

は次を満たす。

\[
E\langle M_{N,\varphi}\rangle_T\le C_{T,\varphi}K_4/N,
\quad E\sup_{t\le T}|M_{N,\varphi}(t)|^2\le C_{T,\varphi}K_4/N.
\tag{MAX}
\]

全integrandはreference filtrationに適合する。macroscopic時間変更にはF_{N^2t}^{ref}を使う。

Itô公式、FDR、continuityから、

\[
\bar Y_t-\bar Y_s
=-\frac1{2c}\int_s^tU_\varphi(z(N^2u))du
 +\frac{B_\varphi(z(N^2t))-B_\varphi(z(N^2s))}{N^2}
 -(M_{N,\varphi}(t)-M_{N,\varphi}(s)).
\]

Consequently

従って、
\boxed{
\omega_{\bar Y_N,\varphi}(\delta;T)
\le C_\varphi\delta+C_\varphi/N+2\sup_{t\le T}|M_{N,\varphi}(t)|.
}
\tag{MOD}
\]

このmartingaleは§5の終端時刻依存M^{(tau)}とは別である。固定終端分散をpath maximumへ無断で昇格していない。

---

## 16. Reference dynamic LLN

sup normで有界な可算smooth separating family {phi_j}を取り、

\[
d_w(\mu,\nu)=\sum_{j\ge1}2^{-j}
 (|\langle\mu-\nu,\varphi_j\rangle|\wedge1).
\]

有限test切断、MOD、P(T)のcompact性からreference経験測度のC-tightnessを得る。総massはexactに1であり、各経路は連続である。

REF-VとMRから全有限次元分布がdeterministic heat pathへ収束する。連続経路の部分列極限で全有理時刻の一致を示せば、全時刻で一致する。従って、

\[
\boxed{
\sup_{t\le T}d_w(\bar\pi_N(t),\mathcal E_t)\longrightarrow0
\quad\text{in probability}.
}
\tag{REF-DLLN}
\]

同値な直接証明では、modulus許容誤差ごとに固定有限時間gridを選び、fixed-time L2誤差に有限union boundを使い、残りをMODとEの連続性で埋める。gridはN→∞より前に固定し、O(N^2/h)点のgridを使わない。

reference側の証明全体にはepsilonも旧cat H2aも現れない。

---

## 17. Catへの輸送：ここでのみPCを使用する

継承PCは、全testに共通のcoupling、exactなcat marginal、独立site copies、共通初期slow stateを与える。任意の合法clockはpathwise phase補正で復元される。使用する結論は、

\[
E\sup_{t\le T}|Y^{cat}_{N,t}(\varphi)-\bar Y_{N,t}(\varphi)|^2
\le C_{T,\omega,K_4}\|\varphi\|_\infty^2N^4\varepsilon
 [1+\log(2+N^2T/\varepsilon)]^4.
\tag{PC}
\]

有限個のtestを同時に扱い、d_wのtailを切ることで、PC-budgetが消えれば二つの経験場pathの距離が確率で消える。REF-DLLNと合わせてcat dynamic LLNを得る。これは再抽選したfast processではなく、元cat marginal lawのstatementである。

拡大したcat/Brownian joint filtrationではmartingale計算をしない。

---

## 18. 全epsilon-scopeとalpha>4の系

まず要求されたepsilon_N<=N^{-alpha}、alpha>6で主定理を適用する。

継承PCのdriver couplingとgauge評価にはepsilon<N^{-6}の前提がない。§7は比較誤差の消失をalpha>4で明記する。これは依存scopeの確認であり、PCそのものの再証明ではない。

Nが十分大きく、0<epsilon<=N^{-alpha}とする。L(epsilon)=1+log(2+C_TN^2/epsilon)と置けば、epsilon L^4の微分は、

\[
L^3\left[L-4\frac{C_TN^2/\varepsilon}{2+C_TN^2/\varepsilon}\right],
\]

であり、十分大きいNでは全許容区間で正になる。従って各固定alpha>4について、

\[
\sup_{0<\varepsilon\le N^{-\alpha}}
N^4\varepsilon[1+\log(2+C_TN^2/\varepsilon)]^4
\le C_{T,\alpha}N^{4-\alpha}(\log N)^4\to0.
\]

epsilon=e^{-N}ではO_T(N^8 e^{-N})、epsilon=e^{-N^2}ではO_T(N^{12} e^{-N^2})である。log(epsilon^{-1})=O(log N)は仮定していない。

以上から、継承PCを記載された適用範囲で受け入れる場合、cat dynamic LLNは全固定alpha>4でも成立する。この系もDEPENDENT ON PCである。reference定理はPCから独立である。

---

## 19. 誤差台帳

| object | certified bound | role |
|---|---:|---|
| Brownian-generated empirical variance | 4 K4 ||phi||_infty^2 / N | fixed-time fluctuations |
| initial empirical variance | eta_N ||phi||_{C^{m0}}^2 | propagated initial randomness |
| integrated covariance residual nuclear norm | C/N | exact Dynkin endpoints |
| weighted local-equilibrium remainder | C||theta||C3 ((t-s)/N+N^-2) | mean response |
| FDR aggregate endpoint | C||phi||C1/N | approximate heat equation |
| equipartition remainder | C((t-s)||theta||C1/N+||theta||infty/N²) | mean response |
| finite-volume Green error | C rho^{N-2} | diffusion coefficient |
| shell-uniform mean response | C_T ||phi||C7/N | independent MR theorem |
| requested MR squared error | C_T² ||phi||C7²/N² | conditional mean variance |
| initial expected profile | chi_N(T,phi)->0 | bias; no assumed rate |
| reference path martingale | E sup |M|² <= C_T K4/N | C-tightness |
| cat/reference path comparison | PC budget | inherited law-preserving transport |

---

## 20. 証拠状態と運用状態

- 二次generator、HS散逸、固定rank評価、NV-E：指定reference SDEから今回証明。
- 条件付きDynkin、縮約covariance、重み付きreplacement、equipartition、MR-unif：全初期shell状態に一様に今回証明。
- reference fixed-time LLN / C-tightness / dynamic LLN：今回の帰結として証明。
- cat dynamic LLN：継承PCに依存。旧cat H2a/H2V/quartic packetには非依存。
- alpha>4の系：継承PCの記載適用域に依存。依存分離と予算の単調性を確認。
- 旧H2aの全proof：今回再認証せず、使用もしない。
- 旧signed-correlation / polymer / Riesz経路：FROZENのまま。本証明では不要。
- PCの有限horizon coupling proof：継承入力。今回独立に再認証しない。
- 文献上の新規性、独立第三者検証：主張しない。

有限check_algebra.pyはFDR、continuity、equipartition、full／縮約noise、記号的4×4 resolvent、有限行列のHS恒等式、commutator rank、Green代数を検査する。これらは反対検査であり、一般Nの証明を代替しない。

---

## 21. Research OS更新差分

最終目標と初期law classは保持した。取り除いた依存は旧cat H2aである。新しい入力は、二次散逸から得るBrownian条件付き分散の平均評価と、shell上一様のreference平均応答定理である。第四moment tensor全体を解かず、rank-four commutator observableだけをdirectional第四moment envelopeで評価した。covarianceのFourier計算は二次momentの条件付き平均計算であり、path tightnessには別の合法reference martingaleを用いた。最後のcat輸送だけにPC依存を残す。
