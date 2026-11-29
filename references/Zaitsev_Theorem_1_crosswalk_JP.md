# 一サイトcat近似で用いる独立和の結合

[英語原文](Zaitsev_Theorem_1_crosswalk.md) の日本語訳。以下の取得・照合結果は原文に記録された過去の検査であり、今回新たに原論文を取得した結果ではない。

**出典。** A. Yu. Zaitsev, *Estimates for the Strong Approximation in Multidimensional Central Limit Theorem*, Proceedings of the ICM, Beijing 2002, vol. III, pp. 107–116。印刷頁108のTheorem 1はSakhanenko [24] による結果である。arXiv投稿日は2003年4月24日。原文PDFは10頁で、PDF第2頁の上部に誤差の定義、下半分に $\mathcal S_1(\tau)$ の定義があり、Theorem 1は式(1.1)で終わる。保存したPDFのこの表示を用いて照合した。[公式PDF](https://arxiv.org/pdf/math/0304373#page=2) · [版履歴](https://arxiv.org/abs/math/0304373)

**ファイルの識別。** 指定URLおよび版を指定した別のダウンロードは、いずれもHTTP 200、149,875バイトであった。両ファイルのSHA-256は **b1d1c10ebc87adf97c3a49fa5c16938c78b78b837ff207e8fde497d41e2cdf8d**。ここで比較した固定PC原稿のSHA-256は **0f128c3c55dcc78bf378330666e6da2956411b45fa3681dcadbf5a1bfdd78526**。[固定版PDF](https://arxiv.org/pdf/math/0304373v1) · [PC原稿](../research/manuscripts/H2PATH_PC_AUDIT_1_proof.md)

## 引用定理が供給するもの

有限個の独立な実入力 $D_1,\ldots,D_n$ に対して、**一つの** $\tau>0$ を選ぶ。各入力は

$$
\mathbb E D_i=0,\qquad
\mathbb E[|D_i|^3 e^{|D_i|/\tau}]\le \tau\mathbb E D_i^2
$$

を満たさなければならない。これが $\mathcal L(D_i)\in\mathcal S_1(\tau)$ の定義条件である。定理は共通確率空間上に、それぞれ指定された周辺法則を持つ独立な法則上のコピー $X_i$ と、$\mathbb E G_i^2=\mathbb E D_i^2$ を満たす独立な中心化Gaussian変数 $G_i$ の列を構成する。各列内の独立性がその積周辺法則を定め、二列の**間の**同時法は結合によって選ばれる。各 $D_i$ の法則および分散は異なってよい。

$$
V^2=\sum_{i=1}^n\mathbb E D_i^2,\qquad
\Delta=\max_{1\le k\le n}\left|\sum_{i=1}^k(X_i-G_i)\right|
$$

と書くと、式(1.1)は絶対正定数 $c$ に対して $\mathbb E e^{c\Delta/\tau}\le1+V/\tau$ を与える。分散0の入力はほとんど確実に0なので、双方の列から一度除き、その後に戻してもよい。[Zaitsev, p.108, Theorem 1, (1.1)](https://arxiv.org/pdf/math/0304373v1#page=2)

## 仮定を確認する箇所

以下の記法は固定PC原稿に従う。窓の半幅は $m\ge1$、格子ステップ数は $L\ge1$、$J=\lceil L/(6m)\rceil$、指定の正弦観測量では $C_b=\|b\|_\infty=1$ である。長さ $6m$ のブロックは有限窓過程から構成する。独立なイノベーションによって、互いに素な区切りベクトル $\eta_0,\ldots,\eta_J$ と内部ベクトル $\chi_0,\ldots,\chi_{J-1}$ を得る。PC §§5.1–5.2ではブロックを左部、中央部、右部に分ける。

### 第一段階（PC §5.3）

- **実際の入力と法則：** すべての区切り部分 $\eta$ を固定する。独立な標準正規変数 $g_0$ による $\Gamma_0=\sqrt{\ell(\eta_0)}g_0$、続いて中心化された内部ブロック和 $Y_0,\ldots,Y_{J-1}$ を取る。
- **独立性：** $\eta$ の下で各 $Y_j$ が読むのは $\chi_j$ のみである。内部ベクトルと補助正規変数は条件付き独立となる。
- **中心化：** 左右の項から条件付き平均を除く。中央部は内部のみを読み、平均0で区切り部分から独立である。補助正規変数の条件付き平均も0である。
- **Gaussian分散：** それぞれ $\ell(\eta_0)$ と $v(\eta_j,\eta_{j+1})=\operatorname{Var}(Y_j\mid\eta)$ に一致させる。累積時計 $Q_l=\ell(\eta_0)+\sum_{j<l}v(\eta_j,\eta_{j+1})$ は、厳密な分散恒等式によって $T_l+\ell(\eta_l)$ に等しい。
- **共通スケールでのモーメント条件：** 中心化ブロックは $\lvert Y_j\rvert\le10C_bm$ を満たす。条件付きGaussian変数 $\Gamma_0$ の標準偏差も $10C_bm$ 以下である。
- **所定の周辺法則の保存：** PC §4では区切り部分に関して可測に結合を選び、入力に関して測度を分解する（disintegration）。新しいGaussian座標を既存の変数に付加できる。分散時計の時刻間を補間することで、条件付き標準Wiener過程を得る。

### 第二段階（PC §§5.4–5.5）

- **実際の入力と法則：** 無条件の変数 $A_j=\mu(\eta_j)+W^\eta(T_{j+1})-W^\eta(T_j)$ を用いる。ここで $T_j=\sum_{i<j}v_0(\eta_i)$。
- **独立性：** $\eta$ を条件とすると、Wiener増分は互いに素な確定時計区間にわたる。条件付き特性関数は、$j$ 番目の因子が $\exp(it_j\mu(\eta_j)-t_j^2v_0(\eta_j)/2)$ となる積に分解される。独立同分布の $\eta_j$ について積分すると、$A_j$ は独立同分布となる。
- **中心化：** 区切り部分を条件とした平均は $\mu(\eta_j)$ である。二つの境界平均寄与 $\lambda_1,\lambda_3$ がともに平均0なので、無条件平均も0である。
- **Gaussian分散：** $\operatorname{Var}(A_j)=\mathbb E v_0(\eta_j)+\mathbb E\mu(\eta_j)^2=6m\sigma_m^2$ に一致させる。PC §5.5では、単一ブロック内および隣接境界をまたぐ各ラグの対を数えて最後の等式を得る。
- **共通スケールでのモーメント条件：** 条件付き正規分布のシフトは $\lvert\mu\rvert\le4C_bm$、標準偏差は $\sqrt{v_0}\le10C_bm$ を満たす。これらの条件付き法則について平均することで、式(1.1)を適用する中心化混合法則を得る。
- **所定の周辺法則の保存：** $A$ ベクトルに関する測度分解を通じて同じ空間に第二段階の結合を付加し、第一段階の同時法と誤差評価を保存する。Gaussian増分は較正された共通分散を持つ。

条件付き構成、時計の変更、測度分解は模型の証明に含まれる工程である。その詳細および元のHaar法則への復元は [PC原稿 §§4–8](../research/manuscripts/H2PATH_PC_AUDIT_1_proof.md) にある。

## 有界加数と混合加数に共通するスケール

$D=\max(1,10C_b)$ とする。中心化加数 $Z$ が $|Z|\le Dm$ を満たせば、

$$
\mathbb E|Z|^3 e^{|Z|/(Cm)}\le Dm\,e^{D/C}\,\mathbb E Z^2.
$$

$C$ を $D$ に比べて十分大きく取ることで、分散0の場合を含め、所定の条件を得る。この計算は固定した各環境の下で適用できる。[PC §3、有界変数](../research/manuscripts/H2PATH_PC_AUDIT_1_proof.md)

混合の計算（GM）では、加数の条件付き法則を $m(t+vG)$ と表す。$G$ は標準正規変数、$|t|,v\le D$、$v\ge0$ とする。$uD\le1$ となる $u>0$ を選ぶ。不等式 $|t+vG|^3\le4(|t|^3+v^3|G|^3)$、上界 $|t|^3\le Dt^2,\ v^3\le Dv^2$ および $\mathbb E e^{|G|},\ \mathbb E|G|^3 e^{|G|}$ の有限性から、$t,v,u$ に一様な定数 $K_D$ によって

$$
\mathbb E_G|t+vG|^3e^{u|t+vG|}\le K_D(t^2+v^2)
$$

となる。また $\mathbb E_G(t+vG)^2=t^2+v^2$ である。$uK_D\le1$ とし、$m^3$ を掛け、混合法則について平均すると、$\tau=m/u$ でSakhanenko条件を得る。同じ評価は $t=0$ とすれば第一段階の補助正規変数にも適用できる。有界入力の定数と $1/u$ の大きい方を取れば、一つの $C$ が得られる。$C$ を増やすと指数重みが減り、許容される右辺が増える。したがって両段階は $\tau=Cm$ を使用する。$C$ は $C_b$ のみに依存し、窓、長さ、区切り部分の値および混合法則に一様であり、分散がいくら小さくても成り立つ。[PC §3、GM、および§6](../research/manuscripts/H2PATH_PC_AUDIT_1_proof.md)

## 指数評価がAに入る仕組み

各適用において $V/\tau=O(\sqrt{J+1})$ である。式(1.1)へのMarkovの不等式の適用と、得られる指数裾の積分から $\|\Delta\|_2=O(m\log(J+2))$ を得る。PC原稿では、分散時計の補正、Gaussian補間、有界な不完全ブロックによって、有限窓過程の最大 $L^2$ 誤差 $O(m\log(2+L))$ を得る。続いて窓の打切りを制御し、その分散率をcatの値 $1/2$ に補正し、$m$ を $\log(2+L)$ のオーダーに選び、元のHaar初期点を復元する。二乗することで、有限格子の最大二乗モーメント評価 $C_A(1+\log(2+L))^4$ を得る。$C_A$ は $L$ に先立って選ぶ。$L=0$ ではWienerの時刻0の値と空和がともに消える。これら最後の工程はAの数学原稿上の証明におけるcat固有の適用である。保存済みのLeanの含意は依然としてAを入力に取る。[固定引用監査](../research/A_CITATION_AUDIT.md) · [統合証明](../research/PROOF.md)
