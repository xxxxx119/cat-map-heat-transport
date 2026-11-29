# H2PATH-PC-AUDIT-1
## 有限horizon最大L2強近似・記憶長一様性・法則保存PCの監査

**判定：FINITE-HORIZON MAXIMAL-L2 COUPLING VERIFIED / LAW-PRESERVING PC VERIFIED / OLD-H2a-FREE CAT DYNAMIC LLN CONSOLIDATED.**

ここでVERIFIEDとは、以下の引用定理と明示的な接続証明に基づく本研究内の認証である。第三者検証、形式証明、新規性認定を意味しない。reference dynamic LLNは修正版reference原稿からのINHERITED入力であり、今回その平均応答・熱極限の全証明を再監査したわけではない。PCの結論そのものは今回の入力として使わない。

最終scope：固定T<infinity、omega0>0、指定initial class I_N^{H2,rot}、すべての固定alpha>4、0<epsilon_N<=N^{-alpha}。元catとBrownianのjoint couplingはhorizonごとに異なってよい。元のcat marginal lawとsitewise product構造はexactに保つ。

## 0. 入力・文献・証拠状態

入力原稿：

- H2PATH_GAUGE_1_proof.md：今回の監査対象。元の§5の有限memory構成を以下で証明し直す。
- H2PATH_REF_DISS_1_proof.md：reference LLNの継承元。DS式の欠落とDSI式の終端ノルム欠落だけを別ファイルで修復する。

採用した文献：

[Y98] L.-S. Young, *Statistical properties of dynamical systems with some hyperbolicity*, Ann. Math. 147 (1998), 585–650. 著者稿§6 Theorem 4、PDF p29。
https://cims.nyu.edu/~lsy/papers/towers-billiards.pdf

[CDKM24] C. Cuny, J. Dedecker, A. Korepanov, F. Merlevède, *Rates in almost sure invariance principle for nonuniformly hyperbolic maps*, arXiv:2307.12714v2 (1 July 2024). §2.1.1、Theorem 2.4、§§3.2–3.5、Proposition 3.5(4)、Proposition 3.8(2)。
https://arxiv.org/pdf/2307.12714v2

[CDKM18] 同著者、*Rates in almost sure invariance principle for quickly mixing dynamical systems*, arXiv:1811.09094v1. §§3.3–3.4、(3.14)–(3.18)における条件付き分散修復と有限確率couplingが構成上の参照先。
https://arxiv.org/pdf/1811.09094v1

[Z03] A. Yu. Zaitsev, *Estimates for the Strong Approximation in Multidimensional Central Limit Theorem*, arXiv:math/0304373v1. 印刷頁108、Theorem 1 (Sakhanenko [24]) と(1.1)。今回採用する独立変数couplingの正確なstatementをここで確認した。
https://arxiv.org/pdf/math/0304373

[ET13] N. El Karoui, X. Tan, *Capacities, Measurable Selection & Dynamic Programming Part I: Abstract Framework*, arXiv:1310.3363. 印刷頁14、Theorem 2.23(ii)：analytic setの可測selection。以下のconditional couplingの可測化に使う。
https://arxiv.org/pdf/1310.3363

原著の所在：A. I. Sakhanenko (1984), *Rate of convergence in the invariance principle for variables with exponential moments that are not identically distributed*, Trudy Inst. Mat. Sib. Otd. AN SSSR 3, 4–49。原著全文への取得は今回失敗した。したがって原著全文の読了とは記載しない。採用statementの証拠は[Z03]の明示的再掲定理であり、[CDKM18]の有限確率式とも照合した。原著の証明自体を再証明するものではない。

[Y98]のTheorem 4、[CDKM24]のTheorem 2.4/Propositions 3.5/3.8、[CDKM18]の条件付きvariance/coupling式、[Z03]のTheorem 1、[ET13]のTheorem 2.23はページ画像でも確認した。a.s. ASIPの最終statementは有限最大L2の入力に使わない。

## 1. 中心定理

M=[[2,1],[1,1]], T(y)=My mod 1, b(y)=sin(2pi(1,2).y)。Haar yに対しS_n=sum_{j<n}b(T^jy)。

**Theorem SA-CAT-L2.** あるC=C(T,b)が存在し、すべての整数L>=1について、Haar yと標準Brownian motion Bを同じ確率空間へ構成でき、

\[
\left\|\max_{0\le n\le L}\left|S_n-2^{-1/2}B(n)\right|\right\|_2
\le C[1+\log(2+L)]^2. \tag{SA-CAT}
\]

CはN,epsilon,Lに依存しない。yとBの独立性は要求しない。catの有限vectorのみならず、そのyから定まる元の全cat過程のmarginal lawを維持する。誤差保証は指定有限horizonについてである。

**Theorem PC.** 上のcouplingの独立site copiesと、そこから独立なz0を使う。回転gaugeによる比較から、同じinitial stateを持つreference SDEとの間で

\[
\mathbb E\sup_{0\le t\le T}|Y^{cat}_{N,t}(\varphi)-\bar Y_{N,t}(\varphi)|^2
\le C_{T,\omega_0,K_4}\|\varphi\|_\infty^2
N^4\epsilon[1+\log(2+N^2T/\epsilon)]^4. \tag{PC}
\]

任意clockの元joint lawも保持する。referenceのgeneratorはA+(1/4)Sである。

このPCとINHERITED reference dynamic LLNから、すべての固定alpha>4、0<epsilon_N<=N^{-alpha}について、元catの弱測度path空間でのdynamic LLNが従う。旧cat H2aは依存先に存在しない。

## 2. 指定catの有限window primitive [FW]

指定Mはdeterminant 1の双曲トーラス自己同型であり、固有値はlambda=(3+sqrt5)/2とlambda^{-1}。Haarは保存される。非零integer characterの反復frequencyは非有界となるので、有限Fourier sumsの相関、次いでL2近似からHaar mixingを得る。全正整数pについてT^pはergodicである。Haarのunstable conditional measureはLebesgue型なのでSRB measureとして使える。

[Y98] Theorem 4のAnosov/ Axiom A指数return構成を採用する。uniform stable/unstable contraction、Markov return cylinders、bounded distortionが[CDKM24] §2.1.1の条件を満たす。この一siteの力学系とobservableは固定され、N,epsilon,Lはこの文献適用に入らない。

[CDKM24] Theorem 2.4はmeasure-preserving Lipschitz semiconjugacyを持つMarkov-shift towerを与え、指数return momentを保つ。§§3.2–3.4は元observable過程と同法則のstationary Markov trajectoryとiid innovationsを構成する。Proposition 3.5(4)の指数meeting tailとProposition 3.8(2)を組み合わせる。

aperiodic caseでは、元過程と同法則のstationary X_i、iid standard-Borel innovations xi_iと、一つのshift-covariant関数G_mにより、

\[
X_i^{(m)}=G_m(\xi_{i-m},\ldots,\xi_{i+m}),\quad
\mathbb EX_i^{(m)}=0,\quad |X_i^{(m)}|\le C_b,
\]
\[
\mathbb E|X_i-X_i^{(m)}|\le C_0e^{-c_0m}. \tag{FW}
\]

CDKMの構成では、将来innovationsを独立copyでspliceしたtrajectoryを条件付き平均してX_{m,i}を作り、さらに有限innovation windowに条件付き平均してtilde X_{m,i}を作る。splice後のtrajectory marginalは元のstationary lawだから平均0を保つ。条件付き平均はsup normを増やさない。stationarityから同じG_mをすべてのiで使える。各iに別々のcouplingを作っているのではない。

### 固定周期の扱い

towerのreturn lengthsのgcdがp>1なら、その周期を無視してFWを単時刻で適用しない。pは一site towerの固定整数である。

towerのcyclic component C_l上の正規化測度をP_lとする。pi_*P_l<=p HaarかつT^p-invariant。[上記の]T^p-ergodicityによりpi_*P_l=Haar。したがってcomponent上のp-step towerで

\[
b_p(y)=\sum_{a=0}^{p-1}b(T^ay)
\]

を扱えば、元Haar過程のp個ずつのblock sumsと同法則であり、aperiodic return h_A/pに指数tailがある。b_pはcentered bounded Hölderで|b_p|<=p、異なるblockのcovarianceは0、varianceはp/2。以下のFW–FM議論をこのgrouped processへ適用し、最後に元の時刻へ戻す。pに依存する定数は固定C(T,b)へ含める。元の時間単位とlawを変えたまま終えない。

以下の主計算はp=1表記で書く。周期caseへの帰還は§9末尾に示す。

## 3. 独立変数強近似primitive [SA-IND]

[Z03] Theorem 1に従い、centered独立変数Z_1,...,Z_Jが

\[
\mathbb E|Z_j|^3e^{|Z_j|/\tau}\le\tau\,\mathbb EZ_j^2
\]

を共通tau>0で満たすとする。このとき、元joint lawを保つ独立copy列と同varianceの独立centered Gaussian列G_jをcoupleでき、

\[
\mathbb E\exp(c_S\Delta_J/\tau)\le1+B_J/\tau,
\quad B_J^2=\sum_{j\le J}\mathbb EZ_j^2,
\]
\[
\Delta_J=\max_{l\le J}\left|\sum_{j\le l}(Z_j-G_j)\right|,
\tag{SA-IND}
\]

となる。c_S>0は普遍定数。variance lower boundはない。

もしtau=C_1m、各variance<=C_2m^2なら、Markovにより

\[
\mathbb P(\Delta_J>u)
\le \min\{1,C(J+1)e^{-cu/m}\}. \tag{SA-tail}
\]

u_*=Cm log(C(J+1))でtail積分を分け、

\[
\mathbb E\Delta_J^2=2\int_0^\infty u\mathbb P(\Delta_J>u)\,du
\le C m^2\log^2(J+2). \tag{SA-L2}
\]

これは有限確率定理の積分であり、a.s. ASIPのrandom constantを積分したものではない。

### bounded変数とGaussian mixtureの一様条件 [GM]

|Z|<=Dmなら、tau=C_D mを十分大きく取ることで
E|Z|^3 exp(|Z|/tau)<= Dm exp(Dm/tau) EZ^2<=tau EZ^2。

第二段階には、A=mu+sG、G standard Gaussian conditional on (mu,s)、|mu|<=Dm、0<=s<=Dm、E mu=0、を使う。t=mu/m、v=s/mとする。0<u<=1/Dなら

\[
\mathbb E_G |t+vG|^3e^{u|t+vG|}
\le4e^{uD}\{ |t|^3\mathbb Ee^{uD|G|}
+v^3\mathbb E(|G|^3e^{uD|G|})\}
\le C_D(t^2+v^2).
\]

最後は|t|^3<=D t^2、v^3<=Dv^2とGaussianの有限指数moment。uをさらにuC_D<=1に取り、外側の平均を取ると

\[
\frac u m\mathbb E|A|^3e^{u|A|/m}\le\mathbb EA^2.
\tag{GM}
\]

EA^2=E(mu^2+s^2)、EA=0である。したがってtau=m/uでSA-INDを使える。小さいvariance、rare mixture、variance0を除外していない。C_Dはmやmixing lawに依存しない。第一段階のcentered Gaussianもmu=0として含まれる。

## 4. 条件付きcouplingの可測化とgluing [KERNEL]

有限horizonのenvironment eta=(eta_0,...,eta_J)はstandard Borel spaceにある。etaごとの独立変数のproduct law mu_eta、Gaussian product law nu_etaはBorel probability kernelsである。

P(R^{2(J+1)})をPolish probability spaceとし、marginalsがmu_eta,nu_etaで、SA-INDの指数costが共通bound 1+C sqrt(J+1)以下となるcouplingsの集合を考える。marginal equalitiesはBorel条件、nonnegative continuous exponential costの積分はBorel（かつcoupling変数でlower semicontinuous）。したがってadmissible setのgraphはBorel、各sectionはSA-INDにより非空。

[ET13] Theorem 2.23(ii)のanalytic selectionからuniversally measurable selectorを取る。今回固定されたeta lawの完備化上で可測であり、必要ならnull setを変更してBorel-kernel versionを取れる。全environmentで同時に特別なsmooth selectorを要求しない。

このcoupling kernelをfirst marginalに関してdisintegrateし、既存の元変数列へGaussianを付加する。元のeta・interior・observable vectorのjoint lawを置換しない。

conditional Gaussian incrementsを、そのconditional cumulative variance時刻上へ置き、独立Brownian bridgesで埋める。duration0の区間はzero incrementとして潰し、最後から先を独立Brownianで延長する。各eta条件付きで得られるW^etaのlawは標準Wiener lawだから、(eta,W^eta)のmarginalではW^etaはetaと独立。しかし元のinteriorやYとの独立性は主張しない。

第二couplingもA-vectorに関してdisintegrateして付加する。その操作は既存の全変数とfirst-stage errorsのjoint lawを保存する。以下のtriangle inequalityは、この一つにglueされた空間上で行う。

## 5. 記憶長一様な有限memory補題 [FM]

**Lemma FM.** iid standard-Borel innovationsとmeasurable f_mに対し

\[
Z_i=f_m(\xi_i,\ldots,\xi_{i+2m}),\quad |Z_i|\le C_b,\quad EZ_i=0.
\]

\[
\sigma_m^2=\gamma(0)+2\sum_{r=1}^{2m}\gamma(r),\quad
\gamma(r)=\operatorname{Cov}(Z_0,Z_r).
\]

すべてのm>=1,L>=1で、標準Brownian Bとのlaw-preserving couplingが存在し、

\[
\left\|\max_{n\le L}\left|\sum_{i=1}^nZ_i-\sigma_m B(n)\right|\right\|_2
\le C(C_b)m\log(2+L). \tag{FM}
\]

Cはf_m、alphabet、m,Lに依存しない。sigma_m^2>=0はVar(S_n)/nの極限から従い、sigma_m^2<=C_b^2(4m+1)。

### 5.1 6m-blockの全window

J=ceil(L/(6m))、B_j=sum_{i=6jm+1}^{(6j+6)m}Z_iとする。

\[
\eta_j=(\xi_{6jm+1},\ldots,\xi_{(6j+2)m}),\quad
\chi_j=(\xi_{(6j+2)m+1},\ldots,\xi_{(6j+6)m}).
\]

j=0,...,Jのseparators、j=0,...,J-1のinteriorsは互いに独立。

最初の2m個のZはeta_jとchi_j前半にだけ依存する。中央2m個はchi_j全部にだけ依存する。最後2m個はchi_j後半とeta_{j+1}にだけ依存する。各windowは長さ2m+1で、最端の変数もこの範囲内にある。

したがってexactに

\[
B_j=F_1(\eta_j,\chi_j)+F_2(\chi_j)+F_3(\chi_j,\eta_{j+1}),
\quad |F_i|\le2mC_b. \tag{BLOCK}
\]

各Fiのunconditional meanは0。

### 5.2 条件付きvarianceのexact repair

\[
\lambda_1(a)=E_\chi F_1(a,\chi),\quad
\lambda_3(b)=E_\chi F_3(\chi,b),
\]
\[
L_a=F_1(a,\chi)-\lambda_1(a),\quad C=F_2(\chi),\quad
R_b=F_3(\chi,b)-\lambda_3(b).
\]

固定a,bではEL_a=EC=ER_b=0、Cov_chi(L_a,R_b)=0。最後の等式はdisjoint interior halvesから従う。

\[
Y_j=L_{\eta_j}(\chi_j)+C(\chi_j)+R_{\eta_{j+1}}(\chi_j)
\]

はeta条件付きで独立centered、|Y_j|<=10mC_b。

\[
\ell(a)=\operatorname{Var}_\chi(C+R_a),\quad
v_0(a)=\operatorname{Var}_\chi(L_a+C+R_a),
\]
\[
v(a,b)=\operatorname{Var}_\chi(L_a+C+R_b).
\]

全cross termsを展開すると

\[
v(a,b)=\operatorname{Var}L_a+\operatorname{Var}C+\operatorname{Var}R_b
+2\operatorname{Cov}(L_a,C)+2\operatorname{Cov}(C,R_b),
\]

従って

\[
v(a,b)=v_0(a)-\ell(a)+\ell(b). \tag{VS}
\]

0<=v,ell,v0<=C C_b^2m^2。v0をE v0に置き換えない。

### 5.3 第一couplingとvariance clock

独立g0~N(0,1)を追加しGamma0=sqrt(ell(eta0))g0とする。eta条件付きの列(Gamma0,Y0,...,Y_{J-1})へSA-INDを適用する。GMおよびbounded-variable boundから同一tau=C(C_b)mを使用できる。

\[
Q_l=\ell(\eta_0)+\sum_{j<l}v(\eta_j,\eta_{j+1}),\quad
T_l=\sum_{j<l}v_0(\eta_j),
\]

VSのtelescopingにより

\[
Q_l=T_l+\ell(\eta_l). \tag{VS-sum}
\]

Q_lは定義の第一式からnondecreasing。§4のkernel constructionでconditional standard Brownian W^etaを作り、

\[
\left\|\max_{0\le l\le J}\left|
\Gamma_0+\sum_{j<l}Y_j-W^\eta(Q_l)
\right|\right\|_2
\le C m\log(J+2). \tag{C1}
\]

phi_l=W^eta(T_l+ell(eta_l))−W^eta(T_l)はeta条件付きでGaussian、variance<=Cm^2。phi_l同士の独立性は不要で、union tailを積分して

\[
\|\max_{l\le J}|\phi_l|\|_2\le Cm\sqrt{\log(J+2)}. \tag{CLOCK}
\]

### 5.4 第二coupling用の真のiid列

\[
A_j=W^\eta(T_{j+1})-W^\eta(T_j)+\mu(\eta_j),
\quad \mu=\lambda_1+\lambda_3.
\]

etaを固定するとT_jはdeterministicであり、Brownian incrementsは独立でvariance v0(eta_j)。従って

\[
E\left[e^{i\sum_jt_jA_j}\mid\eta\right]
=\prod_j\exp\{it_j\mu(\eta_j)-t_j^2v_0(\eta_j)/2\}.
\]

eta_jのiid性により外側の積分も因数分解する。したがってA_jはunconditionally iid、EA_j=0。

mean boundaryはexactに

\[
\sum_{j<l}(\lambda_1(\eta_j)+\lambda_3(\eta_{j+1}))
=\sum_{j<l}\mu(\eta_j)+\lambda_3(\eta_l)-\lambda_3(\eta_0).
\]

従って

\[
\sum_{j<l}B_j-\sum_{j<l}A_j
=\left(\Gamma_0+\sum_{j<l}Y_j-W^\eta(Q_l)\right)
+\phi_l-\Gamma_0+\lambda_3(\eta_l)-\lambda_3(\eta_0).
\]

Gamma0のL2 normはO(m)、lambda boundaryはpointwise O(m)。C1/CLOCKと合成し、

\[
\|\max_{l\le J}|\sum_{j<l}(B_j-A_j)|\|_2
\le Cm\log(J+2). \tag{C1-return}
\]

A_jは|mu|<=4mC_b、sqrt(v0)<=10mC_bのGaussian mixtureである。§3のGMにより同一scale tau=C(C_b)mのSakhanenko条件を満たす。variance正の下界なしに第二SA-INDを適用できる。

### 5.5 分散のexact calibration

B_jとB_{j+1}が共有するのはeta_{j+1}だけで、そのconditional expectationsはそれぞれlambda3(eta),lambda1(eta)。従って

\[
\operatorname{Cov}(B_j,B_{j+1})=E[\lambda_3(\eta)\lambda_1(\eta)].
\]

距離2以上のBは独立。VSからE v(eta0,eta1)=E v0(eta)。よって

\[
\operatorname{Var}A_j
=E v_0+E(\lambda_1+\lambda_3)^2
=\operatorname{Var}B_j+2\operatorname{Cov}(B_j,B_{j+1}).
\]

gamma(r)=0 for r>2mであるから、さらに直接countにより

\[
\operatorname{Var}B_j=6m\gamma(0)+2\sum_{r=1}^{2m}(6m-r)\gamma(r),
\]
\[
\operatorname{Cov}(B_j,B_{j+1})=\sum_{r=1}^{2m}r\gamma(r).
\]

したがって

\[
\operatorname{Var}A_j=6m\sigma_m^2. \tag{VI}
\]

第二SA-INDとBrownian bridgeの充填により、

\[
\|\max_{l\le J}|\sum_{j<l}A_j-\sigma_m\mathbb B(6ml)|\|_2
\le Cm\log(J+2). \tag{C2}
\]

二couplingは§4のgluingで同一空間に置く。

### 5.6 不完全block・zero variance

6m-grid間のZのpartial sumはpointwise<=6mC_b。Brownianの対応する長さ6m区間のvariance scaleは6m sigma_m^2<=C m^2なので、全J区間のreflection/union tailから最大L2<=Cm sqrt(log(J+2))。J=ceil(L/(6m))まで元のstationary processをpadして、最後の不完全blockも同じ評価で処理する。

sigma_m=0ならVIからA_j=0 a.s.。C1-returnだけでblock-grid誤差が抑えられ、sigma_m B=0と置ける。Brownian自体は任意の標準Brownianを添えてよい。

L<6mの場合は別に、元partial sum<=C_bL<=6C_bmとDoob bound 2sigma_m sqrtL<=CmからFMを得る。『有限個のケース』という不正確な理由で除外しない。これでFMの全量化を閉じた。

## 6. 定数台帳

FMの定数の発生源はC_bのみである。

- |F_i|<=2mC_b、|Y|<=10mC_b。
- variance clocks v,ell,v0<=100C_b^2m^2。
- Sakhanenko scale tau=C(C_b)m、absolute c_S。
- Gaussian-mixture exponential moment constantはC_bのみ。
- conditional selection/disintegrationは追加の数値定数を導入しない。
- all J dependenceはtail prefactorとmaximal Gaussian interpolationからlog(J+2)へ入る。
- f_mの形、innovation alphabet数、variance lower boundは定数へ入らない。

FWから実際のcatへ戻す際のC_0,c_0、周期pは固定一siteモデル(T,b)にのみ依存する。

## 7. FWからSA-CATへ

boundednessとFWから

\[
\|X_i-X_i^{(m)}\|_2\le C e^{-c_0m/2}.
\]

Minkowskiを用いて、

\[
\left\|\max_{n\le L}\left|\sum_{i<n}(X_i-X_i^{(m)})\right|\right\|_2
\le CL e^{-c_0m/2}. \tag{TRUNC}
\]

ここにはiid近似への過程置換ではなく、joint coupling上の差が残っている。

catのHaar Fourier直交性により

\[
E[b(T^jy)b(T^ky)]=\tfrac12\mathbf1_{j=k}.
\]

(M^T)^j(1,2)と±(M^T)^k(1,2)はj!=kで異なる。したがってgamma_X(0)=1/2、gamma_X(r)=0 for r!=0。これは時間独立性を意味しない。

各|r|<=2mについてcovariance差はboundednessとFWから<=C exp(−c0m)。Zmは2m-dependentなので

\[
|\sigma_m^2-1/2|\le Cm e^{-c_0m}. \tag{VAR-APP}
\]

m>=m0(T,b)でsigma_mは1/sqrt2の近くにあり、

\[
|\sigma_m-1/\sqrt2|\le Cm e^{-c_0m}.
\]

同じBrownianの係数を直す最大L2費用は<=C sqrtL m exp(−c0m)。FM、TRUNC、VAR-APPを同一glued coupling上で足すと

\[
a_2(L)\le C\{Le^{-c_0m/2}+m\log(2+L)+\sqrt L\,m e^{-c_0m}\}. \tag{SA-assembly}
\]

m=max(m0,ceil(A log(2+L)))、固定A>4/c0を選べば

\[
a_2(L)\le C[1+\log(2+L)]^2.
\]

a.s. random constant/random onsetのmomentは一度も仮定していない。

### periodic towerの時間復元

§2のperiod p>1なら、grouped covariance gamma_p(0)=p/2、他0を用いて同じ議論をする。grouped Brownian B_*に対しmathbb B(t)=sqrt(p) B_*(t/p)は標準Brownianであり、時刻pnのtargetはmathbb B(pn)/sqrt2=sqrt(p/2)B_*(n)。block内original remainder<=p||b||、Brownian interpolationはO(sqrt(log(2+L)))。grouped couplingから元の有限process vectorをgrouped sumsに関するregular conditional lawで復元する。これもSA-CATと同じlog² rate、同じ元cat marginalを与える。

## 8. 元Haar初期値へのexact law return

元Haar yの有限vector lawを

\[
\mathcal V_L(y)=(b(y),b(Ty),\ldots,b(T^{L-1}y))
\]

のpush-forwardとして定義する。SA-CATのcoupled vectorがこのlawを持つので、Haarのregular conditional distribution Law(y|V_L)を使い、coupled vectorからyを復元する。

結果は、y~Haar、coupled X_j=b(T^jy) (j<L) a.s.、Brownian marginal standardである。yから全future catを定義すれば、その全過程marginalも元のHaar-cat lawとなる。Brownianとの近似保証はLまで。

N sitesへこの一site joint lawの独立copiesを置く。z0を全pair((y_x,B_x))から独立に取る。したがって元のslow/fast initial lawとreference slow/Brownian lawを同時に保つ。couplingはLに依存してよいが、同じN,epsilon,T内のすべての時刻・observableに共通である。

## 9. 回転gaugeと経路比較 [GC]

K=(-Delta+omega0²I) tensor I2、H=diag(K,I)、energy shell |w0|²=2N。momentum rotations D_v=diag_x exp(v_xJ)、R_v=diag(I,D_v)とする。異なるsiteのrotation matricesは可換である。

z^v=R_vu^vとおく。AC入力では通常のchain rule、Brownian入力ではStratonovich chain ruleにより

\[
\dot u^v=A_vu^v,\quad A_v=R_v^{-1}A_NR_v,
\quad A_N=\begin{pmatrix}0&I\\-K&0\end{pmatrix}.
\]

energy座標で

\[
\widetilde A_v=\begin{pmatrix}0&K^{1/2}D_v\\-D_v^TK^{1/2}&0\end{pmatrix},
\quad \widetilde A_v^T=-\widetilde A_v.
\tag{GAUGE}
\]

すべてのcontinuous vに対し右辺は通常のODEを定義し、そのfundamental propagator U_v(s,r)はorthogonal。一般rough-path theoremやsecond-level areaの移植を必要としない。

Ddiff=D_v−D_barとすると

\[
\|\widetilde A_v-\widetilde A_{\bar v}\|_{HS}^2
=2\operatorname{Tr}(Ddiff^TKDdiff)
\le4(\omega_0^2+4)\sum_x|v_x-\bar v_x|^2.
\tag{GAUGE-HS}
\]

operator版は<=C max_x|v_x−barv_x|。各local energyはsitewise momentum回転で不変だからY_phi(R_vu)=Y_phi(u)。P_x=H^{-1/2}H_xH^{-1/2}>=0、sum P_x=Iから

\[
|Y_\varphi(u)-Y_\varphi(u')|
\le\sqrt{2/N}\|\varphi\|_\infty\,|H^{1/2}(u-u')|. \tag{Y-LIP}
\]

初期energy coordinateをw0、同一初期stateの差をe(s)とすると

\[
e(s)=\int_0^s U_v(s,r)(\widetilde A_v-\widetilde A_{\bar v})(r)U_{\bar v}(r,0)w_0\,dr.
\]

orthogonalityとCauchy–Schwarzから期待値を取る前に

\[
\sup_{s\le\tau}|e(s)|^2
\le\tau\int_0^\tau |(\widetilde A_v-\widetilde A_{\bar v})(r)U_{\bar v}(r,0)w_0|^2dr.
\]

IC4-dirからEw0w0^T<=sqrt(K4)I。入力pairがw0から独立なので、そのpairに条件付けて共分散boundを適用する。GAUGE-HSとY-LIPを組み合わせると

\[
E\sup_{s\le\tau}|Y_\varphi(z^v(s))-Y_\varphi(z^{\bar v}(s))|^2
\le C_{\omega_0,K_4}\|\varphi\|_\infty^2\tau^2
\frac1N\sum_x E\sup_{s\le\tau}|v_x(s)-\bar v_x(s)|^2. \tag{GC}
\]

E supをsup Eへ交換していない。site最大ではなくsite平均で、dimension Nの余剰損失はない。

独立性のない入力pairにも、energy shellとoperator版からpathwiseに

\[
\sup_{s\le\tau}|Y_\varphi(z^v)-Y_\varphi(z^{\bar v})|
\le C_{\omega_0}\|\varphi\|_\infty\tau\max_x\sup_{s\le\tau}|v_x-\bar v_x|.
\tag{GC-path}
\]

これをclock補正専用に使う。指数Gronwallは使わない。

## 10. 連続時間補間とclock復元

L=ceil(N²T/epsilon)+2。physical BrownianをB_x(s)=sqrt(epsilon) mathbb B_x(s/epsilon)、比較角度をbar V_x=B_x/sqrt2とする。

V_{x,0}^epsilon(s)=epsilon^{-1/2}int_0^s b(T^{floor(u/epsilon)}y_x)du。

整数microtimesでは誤差はsqrt(epsilon) times SA-CAT。最後のdeterministic partial cellは<=sqrt(epsilon)||b||。Brownian unit-cell modulusはreflection principleにより

\[
P\left(\max_{j\le L}\sup_{0\le u\le1}|\mathbb B(j+u)-\mathbb B(j)|>v\right)
\le\min\{1,4(L+1)e^{-v^2/2}\}.
\]

tail積分から期待二乗<=C log(2+L)。したがって

\[
\frac1N\sum_xE\sup_{s\le N^2T}|V_{x,0}^epsilon(s)-\bar V_x(s)|^2
\le C\epsilon[a_2(L)^2+1+\log(2+L)]. \tag{DRIVER}
\]

同じone-site定数をsite平均している。追加のsite union boundはない。

phase sigma in [0,1)についてf_x(r)=b(T^{floor r}y_x)とおくと

\[
V_{x,\sigma}^epsilon(s)-V_{x,0}^epsilon(s)
=\sqrt\epsilon\left[\int_{s/\epsilon}^{s/\epsilon+\sigma}f_x(r)dr-\int_0^\sigma f_x(r)dr\right].
\]

従ってsup_{s>=0}|difference|<=2sqrt(epsilon)||b||。GC-pathにより経験場差の最大二乗は<=C_T||phi||² N⁴epsilon。

元clock lawがz0,yに依存する場合は、既存couplingへ元のregular conditional kernel Law(sigma|z0,y)でclockを添える。この操作は(z0,y)と(z0,B)のmarginalsを変えない。phase補正はpathwiseなので、この依存を許す。

referenceのmartingale計算にはF_s^{ref}=sigma(z0,B_x(u):u<=s,x)のusual augmentationだけを使う。cat y、cat未来、coupling auxiliary variables、clockをこのfiltrationへ付加しない。

noise振幅はsqrt(2c)=1/sqrt2。J²=−IだからIto補正は−cp=−p/4、generatorはA+(1/4)sum X_x²。

## 11. PC-budgetと全epsilon域

GCへtau=N²TとDRIVERを入れ、phase誤差をtriangle inequalityで加えると

\[
E\sup_{t\le T}|Y^{cat}_{N,t}(\varphi)-\bar Y_{N,t}(\varphi)|^2
\le C_T\|\varphi\|_\infty^2N^4\epsilon[a_2(L)^2+1+\log(2+L)].
\tag{PC-general}
\]

SA-CATを代入してPCを得る。log² couplingの変更は不要だった。

一般a2(L)<=C L^theta log^b(2+L)なら、必要閾値はalpha>(4+4theta)/(1−2theta)。本証明はtheta=0,b=2である。

l(epsilon)=1+log(2+C_TN²/epsilon)、A=C_TN²/epsilonとおく。

\[
\frac d{d\epsilon}[\epsilon l(\epsilon)^4]
=l(\epsilon)^3\left[l(\epsilon)-4\frac A{2+A}\right].
\]

十分大きいNでは0<epsilon<=N^{−alpha}全域で非負。従って

\[
\sup_{0<\epsilon\le N^{-\alpha}}
N^4\epsilon[1+\log(2+C_TN^2/\epsilon)]^4
\le C_{T,\alpha}N^{4-\alpha}(\log N)^4\to0
\quad(\alpha>4). \tag{ALL-EPS}
\]

epsilon=e^{-N}ではO(N^8e^{-N})、epsilon=e^{-N²}ではO(N^{12}e^{-N²})。これらは例示較正であり、全域証明は上の単調性による。

## 12. reference入力の限定修復

reference原稿DSは微分式本体が欠落していた。DSIは終端項||B_tau||²が欠けていた。B=Iでは原表示DSIは0=||I||²を要求し偽である。

正しい式は

\[
\frac d{ds}\|B_s\|_{HS}^2=-2c\sum_x\|[B_s,\mathbb J_x]\|_{HS}^2,
\]
\[
\|B_\tau\|_{HS}^2+2c\int_0^\tau\sum_x\|[B_s,\mathbb J_x]\|_{HS}^2ds
=\|B\|_{HS}^2.
\]

reference原稿の直前のcommutator trace identityから微分式を導き、積分すれば終端項付き式となる。B=IではIが保存され、散逸0、両辺||I||²で一致する。reference原稿の後続NV式は既に(||B||²−||B_tau||²)を持っており、この局所修復と整合する。

原本は変更しない。H2PATH_REF_DISS_1_proof_repaired.mdとunified diffを別保存した。その他のreference定理はINHERITEDであり、本稿のPC証明の入力には使っていない。

## 13. 旧cat H2aを使わない最終統合

固定reference入力は

\[
\sup_{t\le T}d_w(\bar\pi_N(t),\mathcal E_t)\to0\quad\text{in probability},
\]

\[
\partial_t\mathcal E=2\mathsf D\partial_u^2\mathcal E,
\quad\mathsf D=\frac2{2+\omega_0^2+\omega_0\sqrt{\omega_0^2+4}}.
\]

可算smooth separating family phi_j、||phi_j||_infty<=1を使い

\[
d_w(\mu,\nu)=\sum_{j>=1}2^{-j}(|\langle\mu-\nu,\varphi_j\rangle|\wedge1)
\]

を固定する。PCは全testsに共通の同一coupling上で成立する。最初のJ testsを有限Markov/union boundで消し、tailをsum_{j>J}2^{-j}で抑える。ALL-EPSから

\[
\sup_{t\le T}d_w(\pi_N^{cat}(t),\bar\pi_N(t))\to0\quad\text{in probability}.
\]

reference入力と三角不等式から

\[
\sup_{t\le T}d_w(\pi_N^{cat}(t),\mathcal E_t)\to0\quad\text{in probability}.
\tag{CAT-DLLN}
\]

couplingのcat marginalが元lawなので、CAT-DLLNは元cat lawのstatement。異なるN,Tのcouplingを同じ確率空間に置くことは不要。

依存グラフ：

```
Young exponential tower + CDKM law representation/finite-window lemma
      + Sakhanenko exponential coupling (statement checked in Zaitsev)
      + measurable conditional selection/gluing
  -> memory-uniform FM (proved here)
  -> finite-horizon maximal L2 cat coupling log^2 (proved here)
  -> law return + interpolation + arbitrary-clock repair
      + rotation gauge / site-mean comparison (proved here)
  -> law-preserving PC for all fixed alpha>4 (proved here)

reference dynamic LLN (INHERITED, two displays repaired)
      + PC above
  -> old-cat-H2a-free cat dynamic LLN
```

旧cat H2a/H2V、old quartic packets、old-tail、Riesz、CH-polymer、signed covarianceはこの依存グラフにない。

## 14. 有限反対検査とその限界

check_pc_algebra.pyを実行した。exact Fractions/SymPyのみ使用。

- m=1、iid unbiased binary innovationsのlength3 window上の全256 Boolean functionsを正確に中心化し、4096のconditional (a,b) pairsでCov(L_a,R_b)=0とVSを検査した。
- 同じ256例でvariance identity VIとadjacent covariance formulaを検査した。
- signed endpoint coboundaryをm=1およびm=2で検査し、sigma_m²=0を含めてVIが成立した。
- m=2のnonlinear parity例も検査した。
- abstract covariance symbolsによるVS、長さ0..5のtelescoping、symmetric/skew matrixのHS identity、B=I、rational rotation gaugeをexactに検査した。

最初のcheck実行にはgenerator iteratorをvar関数で二回consumeするPython実装エラーがあり、リストへmaterializeして修正した。修正後の検査で数学恒等式の失敗はない。これは検査コード履歴であり証明修正ではない。

これらはCのm一様性、文献仮定、可測selection、coupling theorem、一般dynamic LLNの数値証明ではない。Brownian strong couplingや全cat dynamicsのsimulationは実行していない。

## 15. 最終証拠状態

- SOURCE VERIFIED：上記実際に読んだ引用statementと適用箇所。
- PROVED HERE：FMの全m/L条件、variance repair、Gaussian-mixture条件、kernel gluing接続、有限L2 cat強近似、gauge比較、法則・phase復元、全epsilon budget。
- INHERITED：修復後reference dynamic LLNとinitial classのreference結論。
- REFUTED AS PRINTED：reference原稿の終端項を欠くDSI表示だけ。reference定理全体を反証したのではない。
- NOT CHECKED：原著Sakhanenko全文の証明、reference mean responseの全面再検証、第三者査読、形式証明、新規性。

今回の運用状態はPC audit COMPLETED。継承referenceの真偽を本監査から独立に保証したとは記載しない。最終cat theoremは、その明示されたreference入力と引用定理に依存する。
