# 共通時計を持つ cat 駆動周期鎖の動的エネルギー大数則

## 定理

\(N\ge3,\ \omega>0\)。\(N\) サイトの平面振動子に最近接ばねとピン止め \(\omega^2\) を入れる。各サイトの高速座標は \(M=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)\) で更新し、共通時計で読み出す \(b(y)=\sin(2\pi(y_1+2y_2))\) が運動量を回転させる。初期の同時法、全エネルギー殻、平均・分散・方向別第四モーメントの条件は [定義照合](DEFINITIONS.md) に示した元の `legalInitial` の通りとする。初期期待エネルギー分布の弱極限を \(\rho\) とする。任意の固定 \(\alpha>4,\ T\ge0,\ \delta>0\)、任意の列 \(0<\varepsilon_N\le N^{-\alpha}\) に対し、
\[
 \lim_{N\to\infty}\mathbb P_N\!\left(\exists t\in[0,T]:\
 d_w\!\left(\pi_N^{\rm cat}(t),P_t^*\rho\right)>\delta\right)=0,\qquad
 P_t=\exp(2Dt\partial_u^2),\quad
 D=\frac2{2+\omega^2+\omega\sqrt{\omega^2+4}}.
\]
\(\mathbb P_N\) は共通時計を含む元の標本の法、\(\pi_N^{\rm cat}(t)\) は物理時刻 \(N^2t\) の経験エネルギー確率測度である。以下は引用定理を用いる数学的証明である。証明中で用いる A と Lean の定理への正確な入り口を §5 に示す。

## 1　有限時間・一サイトの結合 A

\(S_k(y)=\sum_{i<k} b(M^iy)\)。必要なのは一つの固定定数 \(C\ge0\) と、各整数 \(L\ge0\) について元の Haar 点 \(Y\) と標準 Wiener の格子値 \(U\) の結合であり、
\[
 \mathbb E\max_{k\le L}|S_k(Y)-U_k/\sqrt2|^2\le C(1+\log(2+L))^4. \tag{A}
\]
[引用条件の照合と証明](A_CITATION_AUDIT.md) はここで用いる補題の一部をなす。帰還語を特定し、枝の全時刻で最短持ち上げが整合することを示してから CDKM の二つの距離条件を検証する。安定商は不変測度に関して全枝、逆 Jacobian は枝ごとに一定で、帰還時間は指数尾を持つ。有限窓は同一の両側 iid 列上に取り、元過程との誤差は \(O(e^{-c m})\) in \(L^1\)。同じ指定行列では二状態のリセット符号化からもこの窓を直接構成できる。一般の概確実 ASIP のランダム定数を二乗積分する段階はない。

窓をずらして \([i,i+2m]\) で読む。長さ \(6m\) のブロックの端に長さ \(2m\) の境界を置くと、全境界を固定した中心化ブロックは独立である。条件付き分散は \(v(a,b)=v_0(a)-\ell(a)+\ell(b)\)。第一の Sakhanenko 結合をこれらのブロックと初期補助正規に用いる。単調な二時計の累積差は末尾の \(\ell\) に等しく、各差の標準偏差は \(O(m)\)。補正後のブロックは条件付き特性関数の積を iid 境界で積分すると iid になり、分散は \(6m\sigma_m^2\)。この混合正規にも同じ尺度 \(O(m)\) で第二の結合を適用できる。二結合を分解・接合し、端数ブロックも含む最大 \(L^2\) 誤差 \(O(m\log(2+L))\) を得る。[Zaitsev, Thm 1](https://arxiv.org/pdf/math/0304373v1#page=2)

異時刻の正弦周波数は互いに直交し、各時刻の分散は \(1/2\)。有限窓の分散率との差は \(O(m e^{-cm})\)。元窓への置換、結合、分散補正の費用は合計で
\(C(Le^{-cm/2}+m\log(2+L)+\sqrt L\,m e^{-cm})\) 以下となる。\(m\) を \(\max(m_0,\lceil a\log(2+L)\rceil)\)、\(a>4/c\) に選ぶ。観測ベクトルに条件付けた元の Haar を戻すと両周辺・全接頭和の費用が保たれ、二乗して (A) を得る。\(L=0\) では積法を取り、費用は零である。ブロックの全式と条件付き選択は [PC 原稿 §§3–8](manuscripts/H2PATH_PC_AUDIT_1_proof.md) に収めた。

## 2　有限格子から時計付きの元経路へ

\(T>0,\ s_*=N^2T,\ L=\lceil s_*/\varepsilon\rceil+2\)。各サイトで (A) の結合から格子値所与の Wiener 経路を補い、その結合の独立な積を slow 初期状態から独立に取る。最後に元法の条件付き分布 \(\mathcal L(\sigma\mid z_0,y)\) に従って共通時計を付ける。これで cat の三変数の周辺も slow と Wiener 場の積周辺も正確に保たれる。後者で確率解析するときは物理時間 \(s\) で初期状態と時刻 \(s/\varepsilon\) までの元の Wiener 経路が生成する filtration を使う。

位相ゼロの角度 \(V_{i,0}(s)\) と \(\bar V_i(s)=\sqrt{\varepsilon/2}\,W_i(s/\varepsilon)\) の格子角度差は \(\sqrt\varepsilon(S_k-U_k/\sqrt2)\) であり、最大二乗期待値の上界は (A) の右辺の \(\varepsilon\) 倍。cat の部分セル誤差は \(\sqrt\varepsilon\) 以下。Wiener の各単位区間での最大変動の正規尾を \(L+1\) 区間で足し、尾確率を積分すればその最大の二乗期待値は \(C\log(2+L)\) 以下。元の位相 \(\sigma\) に戻す際の角度差は、積分区間の両端にある長さ \(\sigma\)（セル時間）の区間の積分差から、全サイト・全時刻で \(2\sqrt\varepsilon\) 以下である。

\(H=\operatorname{diag}(K,I)\)、\(R_v\) をサイトごとの物理回転とする。\(z=R_vu\) と置くと \(u'=R_v^{-1}A R_v u\) であり、連続角度に対してエネルギー内積で等長な時間発展が得られる。位相ゼロと Wiener の比較では変分公式、時間 Cauchy–Schwarz、方向別第四モーメントによる非中心二次モーメントの上界 \(\mathbb E[w_0w_0^\top]\le\sqrt{K_4}I,\ w_0=H^{1/2}z_0\) を用いる。これは各単位方向での Cauchy–Schwarz から従う。係数差の Hilbert–Schmidt ノルムの二乗は \(4(\omega^2+4)\sum_i|V_i-\bar V_i|^2\) 以下。経験量に戻す際に \(1/N\) が出るので、この和はサイト平均になる。初期状態からの独立性を要するこの段階は位相ゼロで行い、時計の補正は殻上の決定論的作用素ノルムで処理する。従って \(\|\varphi\|_\infty\le1\) に対し
\[
 \mathbb E\sup_{t\le T}|Y^{\rm cat}_{N,t}(\varphi)-Y^{\rm ref}_{N,t}(\varphi)|^2
 \le C_{\omega,T,K_4}N^4\varepsilon[1+\log(2+L)]^4.
\]
固定 \(\alpha>4\) では十分大きい \(N\) で \(\varepsilon[1+\log(2+C_TN^2/\varepsilon)]^4\) は許容区間上で単調増加する。上端の評価は \(O(N^{4-\alpha}(1+\log N)^4)=o(1)\) であり、極端に小さい \(\varepsilon\) を含む。時間最大と期待値の順序をここで保つ。[PC 原稿 §§9–11](manuscripts/H2PATH_PC_AUDIT_1_proof.md)・[条件付きの供給](formal/src/H2Analysis/FinalSupply.lean)

## 3　実際の Wiener ゲージ解の流体極限

初期状態 \(z\) と物理 horizon を固定する。連続な角度について、同一経路の分割で一歩を「弾性発展の後に角度増分による回転」とする。ゲージで見ると左端凍結係数の指数積に等しく、角度の一様連続性から同じ horizon の既存解へ収束する。Wiener の角度増分は全 \(\varepsilon>0\) で分散 \(h/2\) の独立正規。対称双線形形式 \(B\) の \(F_B(z)=B(z,z)/2\) に対し回転の三次 Taylor 展開を平均すると奇数項が消え、四次剰余は殻上で \(O(h^2)\)。弾性項を合わせて有限和を取り、固定サイズで \(h\to0\) とすれば、期待値 Dynkin 公式の生成子は
\[
 G_B(z)=B(z,Az)+\frac14\sum_i\left(B(J_i z,J_i z)+B(z,J_i^2 z)\right).
\]
未来の独立増分と解の一意性で同じ解を再始動する。物理時間 filtration で条件付き Dynkin 公式が得られる。対称双線形形式 \(B,C\) の積 \(F_BF_C\) に適用したときの交差項は \(\Gamma_{B,C}=\frac12\sum_i B(z,J_i z)C(z,J_i z)\)。補償マルチンゲールの条件付き二乗増分には \(\Gamma_{B,B}\) の時間積分の条件付き平均が現れる。[二次 Dynkin](formal/src/FixedInitialQuadraticDynkin.lean)・[積と二乗増分の型照合](formal/src/ExpectedProductSquare.lean)

1. **固定時刻の分散。** 運動量、ばね差、ピン止め位置の六成分をサイトごとに並べる。終端熱観測を表す対角行列の Hilbert–Schmidt ノルム平方は \(6/N\) 以下である。後退半群で運ぶと係数の時間微分と生成子が相殺する。各回転の交差項を共通の初期 \(K_4\) と交換子のノルムで抑え、交換子散逸恒等式を終端まで積分する。slow law に関して平均した条件付き分散は全 \(t,\varepsilon\) で \(6K_4/N\) 以下。[後退観測の費用](formal/src/HeatModeCost.lean)
2. **時間振動。** 局所保存則の電流を \(j_i=-2(u_{i+1}-u_i)+G F_i\) と分解する。前進する補正マルチンゲールを \(N^{-2}\) 倍すると、固定モード \(k\) で終端の二乗期待値は \(1152 k^2 T K_4/N\) 以下。二進時刻での最大不等式と連続性から時間最大を抑えられる。残るドリフトと端点差は時刻対 \(s,t\) で \(24k^2|s-t|+24|k|/N\) 以下。時間刻みを先に固定し、その後にサイズを大きくすれば振動条件を得る。[時間振動](formal/src/Oscillation.lean)
3. **条件付き平均。** 確定初期状態 \(z\) について、重み付き位置・運動量相関の Wiener 期待値を拡散時間で積分し、これを相対変位 \(d\) ごとに \(Q_d,P_d\) と書く。殻上で一様に \((2+\omega^2)Q_d-Q_{d+1}-Q_{d-1}-P_d\to0\)、固定 \(d\ne0\) で \(P_d\to0\)。\(2/(2+\omega^2)<1\) を使い有界列上の pinned Green 関数で逆変換すると \(Q_d-G_\omega(d)P_0\to0\)。局所輸送係数の恒等式が \(P_0\) を相殺し、重み付き \(u-De\) の時間積分が零に収束する。格子固有値 \(N^2(2-2\cos(k/N))\to k^2\) と合わせる。元のエネルギー観測の Wiener 平均を \(Y_z\) と書くと、\(Y_z(t)-Y_z(0)+2Dk^2\int_0^tY_z(s)ds\) の残差が殻上の全 \(z\) と全 \(t\le T\) で一様に零となる。積分因子の評価から条件付き平均は初期観測の \(e^{-2Dk^2t}\) 倍に一様に近づく。Wiener の縮尺が全て同じ後退半群を与えるので、サイズ閾値は \(\varepsilon>0\) に共通である。[一様平均の導出](manuscripts/MeanResponse.md)・[条件付き平均と三条件](formal/src/MeanResponse.lean)

各固定モードでは、初期集中と弱収束、上記の平均・分散から固定時刻の収束が従う。時間振動と熱モードの連続性で、有限時間格子から全区間へ移る。\(\rho\) は確率測度なのでモードの決定的な熱経路は連続。\(T=0\) では初期平均・分散だけで同じ結論が出る。

## 4　元法への移送

固定個数のモードで §2 の比較に Markov の不等式を使い、§3 の参照経路の超過確率を足す。\(j\ge J\) の Fourier 距離の尾は全標本・全時刻で \(2^{-J}\) 以下。まずこの尾を \(\delta\) に比べて小さく選び、残りの有限和の同時超過を排除すれば定理の確率極限を得る。比較空間の cat 周辺は元法に厳密に等しい。異なるサイズ間で経路や結合を同じ空間にそろえる必要はない。[元の目標](formal/src/H2Analysis/Model.lean)・[経路から目標への橋渡し](formal/src/H2Analysis/CatBridge.lean)

## 5　証明の境界

数学上の A は [適用条件表](A_CITATION_AUDIT.md) と [PC 原稿](manuscripts/H2PATH_PC_AUDIT_1_proof.md) を合わせた引用付き証明である。参照側は Lean で実際の解から三条件を導く。Lean の最終宣言は次の三つである。名前空間は `H2Path.Model.ResearchQuestion`。

```lean
referenceHydroTheorem_proved : ReferenceHydroTheorem
originalSupply_of_skeleton : oneSiteSkeletonApprox → OriginalSupply
cat_lln_of_skeleton : oneSiteSkeletonApprox → catDynamicLLNTarget
```

A の証明項はこの統合に含まれない。Sakhanenko の引用、有限窓、条件付き分散と二段階結合の数学的な組合せがこの一入力に対応する。Lean 公理表と、この入力の有無は別々に点検する。比較文献上の差と査読の状態は [CLO との照合](CLO_COMPARISON.md) に記した。

