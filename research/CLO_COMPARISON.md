# CLO 第5版との照合と先行研究との差分

2026年11月26日。Canestrari–Liverani–Olla（CLO）, *Heat equation from a deterministic dynamics* の arXiv 固定版を比較した。v4 は2026年5月18日、v5 は同年11月9日。両版の公式 HTML と PDF を開き、以下の式・命題を照合した。arXiv は公刊論文を *Inventiones mathematicae* 245 (2026), 1437–1504 と特定し、v5 に公刊後の訂正を含むと記載する。出版社の組版と全66頁の逐行差分は今回の判定外である。[公式版履歴](https://arxiv.org/abs/2310.13338v5)・[v4 本文](https://arxiv.org/html/2310.13338v4)・[v5 本文](https://arxiv.org/html/2310.13338v5)

## 正規化、時刻、時計

| 項目 | CLO v4 | CLO v5 | H2PATH への帰結 |
|---|---|---|---|
| (2.5) の γ | \(C_0+2\sum_{k\ge1}C_k\) | \(C_0/2+\sum_{k\ge1}C_k\)。漸近分散は \(2\gamma\) | cat では \(C_0=1/2,\ C_k=0\ (k>0)\)。したがって \(\gamma=1/4\)、角度の分散率は \(1/2\)。[旧 (2.5)](https://arxiv.org/html/2310.13338v4#S2)・[新 (2.5)](https://arxiv.org/pdf/2310.13338v5#page=7) |
| (2.14) の熱係数 | \(D/(2\gamma)\) | 同じ表示。\(D=2/(2+\omega^2+\omega\sqrt{\omega^2+4})\) | 新 γ では \(D/(2\gamma)=2D\)。元の \(\exp[-2D(2\pi k)^2t]\) と一致。[v4, §2](https://arxiv.org/html/2310.13338v4#S2)・[v5, §2](https://arxiv.org/html/2310.13338v5#S2) |
| Thm 4.9 の時刻 | \(t\ge0\) の標準族不変性 | \(t\in\varepsilon\mathbb N\)。\(C_0\ge C_*\)、\(0<\varepsilon<\varepsilon_0\)、各 \(N\) | H2PATH はこの標準族を仮定しない。全ての物理時刻に対する比較は元の区分線形角度とゲージ ODE から従う。[v4, §4.3](https://arxiv.org/html/2310.13338v4#S4.SS3)・[v5, Thm 4.9 / Rem 4.11](https://arxiv.org/pdf/2310.13338v5#page=22) |
| §2 (2.2)、新 Rem 4.11 | 初期位相ゼロの \(\lfloor s/\varepsilon\rfloor\) | 同じ式。共通時計 \(\tau\in[0,\varepsilon)\) と境界の同一視により一般時刻の再開を記述 | 物理時間 \(s\) に対して \(\tau_0=\varepsilon\sigma\)。従って更新回数は \(\lfloor(\tau_0+s)/\varepsilon\rfloor=\lfloor\sigma+s/\varepsilon\rfloor\)。Lean の時計は site 共通で、初期法では他の変数と相関してもよい。[v5, pp. 6–7](https://arxiv.org/pdf/2310.13338v5#page=6)・[v5, p. 22](https://arxiv.org/pdf/2310.13338v5#page=22) |

ここで \(C_k=\int b(y)b(f^ky)\,d\mu(y)\)。H2PATH では \(f=M\) が二次元トーラスの cat 写像で、\(\mu\) は Haar 確率、\(b(y)=\sin(2\pi(y_1+2y_2))\)。非零周波数 \((M^T)^k(1,2)^T\) の第二成分は正で狭義増加する。異なる時刻の正弦は Haar 直交し、各時刻の二乗積分は \(1/2\) になる。Lean の照合箇所は `OrbitCovariance.lean` の `haar_orbit_product` と `haar_weighted_orbit_second_moment`。Wiener 側では `DynkinIncrements.lean` の `angleAt_increment_hasLaw` が全 \(\varepsilon>0\) に対する物理時間幅 \(h\) の法 \(N(0,h/2)\) を与える。従って生成子の回転係数は \(1/4\) であり、`Model.lean` の `diffusion`, `heatMode` および `ReferenceFixed.lean` の `heatMultiplier` と整合する。CLO 自身も (2.16)–(2.17), (4.1), Lemma B.1 で同じ三つの係数（分散率、ノイズ振幅、生成子）を区別している。[CLO v5, §2.1](https://arxiv.org/html/2310.13338v5#S2.SS1)・[§4.1](https://arxiv.org/html/2310.13338v5#S4.SS1)・[Appendix B](https://arxiv.org/html/2310.13338v5#A2)

v5 の Thm 4.2 も時刻 \(t,h\) を \(\varepsilon\mathbb N\) に制限する（本文ではさらに \(t\ge h\)、\(\varepsilon^{5/6}<h<2\varepsilon^{5/6}\) 等）。Rem 4.11 が格子外で評価するのは期待エネルギー試験量である。拡散時間 \(u\) を次の格子時刻 \(N^{-2}\varepsilon\lceil N^2u/\varepsilon\rceil\) に丸め、誤差を \(2\varepsilon\|\varphi\|_\infty\) で抑える。これは任意時刻の標準族不変性を与える命題ではない。[v4, Thm 4.2](https://arxiv.org/html/2310.13338v4#S4.SS1)・[v5, Thm 4.2](https://arxiv.org/html/2310.13338v5#S4.SS1)・[v5, Rem 4.11](https://arxiv.org/pdf/2310.13338v5#page=22)

H2PATH は `Model.lean` の `elapsed`, `catState`, `satisfiesCatIVP` で最初と最後の部分セルも合成する。各 site の `clockAngle_shift_le` の角度差は \(2\sqrt{\varepsilon}\) 以下。殻上で \(|\varphi|\le1\) に対する `cat_clock_shift_observe_squared` の時刻 \(s\) の二乗誤差は \(256(10+4\omega^2)s^2\varepsilon\) 以下である。\(s\le N^2T\) ならこの項は \(O_{\omega,T}(N^4\varepsilon)\) になる。これは clock の寄与であり、全比較には別途一地点結合と補間も必要になる。H2PATH の全時刻の結論に、CLO 4.9 の旧時間条件を適用する段階はない。

## 旧監査で指摘された二つの表示式

v5 本文には、旧監査で v4 に対して数値例を挙げた二式にも変更がある。以下は v4 についての診断を保存する際に添える版注である。

- (5.8) で \(j_x=-(2\gamma)^{-1}\nabla u_x+\mathcal GF_x\)。v4 に印刷された最後の符号は負、v5 の符号は正である。H2PATH の \(r_x=q_{x+1}-q_x,\ j_x=-p_x\cdot r_x\) から直接得た式と v5 の符号が一致する。[v4, §5.1](https://arxiv.org/html/2310.13338v4#S5.SS1)・[v5, p. 34](https://arxiv.org/pdf/2310.13338v5#page=34)
- (5.18), Prop 5.5 の Fourier 乗数 \(2\Theta(a,b)/(a+b)\) では、\(\Theta^{-1}-1\) の分母 \(4\gamma^2(a+b)\) が \(2\gamma^2(a+b)\) に変わった。新しい乗数は \(4\gamma^2/((a-b)^2+2\gamma^2(a+b))\)。旧監査の \((a,b,\gamma)=(2,3,1/4)\) で v4 は \(2/9\)、v5 は \(2/13\)。後者は H2PATH の共分散方程式の直接消去と一致する。この一般式を比較した上で、有理数代入を符号・係数の照合例として使った。[v4, §5.2](https://arxiv.org/html/2310.13338v4#S5.SS2)・[v5, p. 36](https://arxiv.org/pdf/2310.13338v5#page=36)

## 定理の差分と新規性の判定範囲

| 一次資料 | 主定理の対象と観測量 | H2PATH との関係 |
|---|---|---|
| Canestrari–Liverani–Olla, Thm 2.7 | 周期 pinning 鎖、各 site の速変数は \(f'\ge\lambda>1\) の円周写像。標準族と初期の平均プロファイルに対し、\(\alpha>6\) で期待経験エネルギーの定量的誤差を評価する。 | H2PATH は特定の可逆 cat 写像、正弦観測量、積 Haar と slow の独立、初期分散・第四モーメントを仮定し、\(\alpha>4\) で固定有限区間の弱距離の経路最大が確率収束する。CLO の写像と初期法の全クラスに対する指数改善は導かない。[CLO v5, Thm 2.7](https://arxiv.org/pdf/2310.13338v5#page=9)・[著者による結論の範囲](https://arxiv.org/html/2310.13338v5#S2.SS1) |
| Komorowski–Olla–Simon, Thm 2.7, Cor 2.8 | 周期 pinned 鎖の確率的速度反転。初期の第四モーメント等の制御から、コンパクト台の時空間試験関数で積分した経験場の \(L^1\) 収束を証明。 | エネルギーの LLN と第四モーメントを用いる先例。駆動、仮定、結論の時間位相が異なる。[同論文 (2.22)–(2.23)](https://arxiv.org/html/2609.11229v1#S2.SS4) |
| Lu–Wang, Thm 2.7 | 自由境界で相互作用範囲が微視的に増大する二成分 pinned 鎖。回転ノイズ下の期待エネルギー測度を、試験関数ごとに有限区間上一様に評価。 | 回転ノイズと熱流体極限を共有する。周期最近接の cat 駆動とランダムな経験場の経路最大は当該定理の対象外。[著者版, pp. 1, 7](https://arxiv.org/pdf/2609.08138v1#page=7) |

H2PATH について区別できた点は、特定の可逆写像について、一地点の最大 \(L^2\) 結合を元の初期法と共通時計をもつ力学に移し、参照 Wiener 過程の時間一様 LLN へ接続する定理の組合せである。高速双曲写像からの拡散、保存的摂動を受ける調和振動子の熱極限、確率的エネルギー場の LLN にはそれぞれ先行例がある。今回の照合は挙げた文献と版についての定理比較であり、全既刊・未刊研究に対する優先権は未確定である。CLO の公刊は H2PATH に対する第三者査読の記録にはならない。[Bardos–Golse–Colonna](https://www.cmls.polytechnique.fr/perso/golse/Articles/BardosFGColonna1997.pdf)・[Bernardin](https://doi.org/10.1016/j.spa.2006.08.006)・[Komorowski–Olla–Simon](https://arxiv.org/abs/2609.11229v1)
