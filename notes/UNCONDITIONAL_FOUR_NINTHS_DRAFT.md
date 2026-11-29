# Unconditional 4/9 Truncated Goldbach Proof Draft (Double-Poisson Reverse Kuznetsov + Old Lemma H Minimax)

> Source: GPT-A proof draft, patched with all 6 cold-start red-team minor fixes (ready for final cold-start re-audit).
> Baseline repo: `C:\Users\18388\.gemini\antigravity\scratch\farey-goldbach-grh` (`route-ghi @ 76ab47bd5ddd7d3d29c9c023950db210975224e0`), Paper 3 `paper/SpectralFiveElevenths_UnconditionalTruncatedGoldbach.tex`.

Paper 3 的方法可以推出所述有向区域，并在平衡端点附近给出 \(O_{f_0,\eta,\varepsilon}(N^{1-9\eta/8+\varepsilon})\) 的非零频界。下文给出证明。

有三处前提边界与符号约定须先明确：
1. 渐近式中的平衡参数须限制为 \(0<\eta<5/9\)。当 \(\eta\ge 5/9\) 时两个截断和恒为零，而取 \(\widehat f_0(0)>0\) 和偶数 \(N\)，奇异级数有正的绝对下界。所述平衡点属于开多边形的范围是 \(0<\eta<1/18\)（\(1/18\le\eta<5/9\) 的补全见第 8 节），下文给出 \(0<\eta\le 1/99\) 的显式 \(9\eta/8\) 节省。
2. 双 Poisson 必须在共轭侧反转 Fourier 符号，并在单位和内显式作 \(d\mapsto -d\) 对齐同余号。
3. 大 \(e\) 的纯对角线界是提取谱窗因子后的算术界，Lemma H 对原始平方范数给出额外的 \(Q_*^2+1\)。这个因子计入 \(N^{O(\rho)}\)，且不会损失最终的 \(9\eta/8\)。

## 1. 原稿归约与记号

采用 Paper 3 原稿 (line 76) 中的 Kloosterman 约定 \(S(m,n;q)=\sum_{x\bmod q}^{*}e_q(m\bar x+nx)\)，以及 \((\mathrm{Sp}.6)\) 的谱系数 \(R_F\)。令
\[
A=N^a,\quad B=N^b,\quad P_*=N^p,\quad c_*=a+b-p,\quad J=N^j,\quad D=N^t,\quad M=B/D.
\]
这里 \(c_*\) 是指数。下文的 \(c\) 是前向迹公式中的整数模数。保留块满足
\[
0\le j\le c_*+\zeta,\qquad r_{\rm opt}\le t\le b/2,\qquad r_{\rm opt}=\min\{b/3,(p-2a+b)/3\}.
\]
固定比例的二进端点可使对数尺度移位 \(O(1/\log N)\)。下文先在精确尺度写指数，最后计入这些移位及截尾参数。

原稿的卷积恒等式将 Möbius 系数分为 Type I 和 Type II。具体地，若 \(\mu_s=\mu\mathbf 1_{n\le N^{r_{\rm opt}}}\) 且 \(\mu_l=\mu-\mu_s\)，则
\(\mu_l*\mu_l*\mathbf 1=\mu-2\mu_s+\mu_s*\mu_s*\mathbf 1\)。
在 \(n\asymp B\) 上，短项 \(2\mu_s\) 消失。将 \(\mu_s*\mu_s*\mathbf 1\) 的前两个变量合乘，乘积 \(\le N^{r_{\rm opt}}\) 的块属于 Type I。其余块的两个因子都至少为 \(N^{r_{\rm opt}}\) 的固定倍数，因为 \(r_{\rm opt}\le b/3\)。交换因子后可取 \(t\le b/2\)。

Type I 在长变量上作整数区间完备化。零模对外层模数平均后给 \(N^\varepsilon JB\)，非零模由 Weil 界给 \(N^\varepsilon A^{3/2}N^{r_{\rm opt}}J\)。除以 \(AB\) 得 \(I_0=j-a\) 和 \(I_1=j+r_{\rm opt}+a/2-b\)。这里使用的 gcd 平均来自
\[
\sum_{n\asymp L}(n,m) \le \sum_{d\mid m}\varphi(d)\#\{n\asymp L:d\mid n\} \ll L\tau(|m|)\qquad(m\ne0).
\]
整数截断在 Type I 完备化时保留。在 Type II，原稿在对数坐标分离截断。宽度 \(\asymp B^{-1}\) 的平滑阶跃与整数截断在采样点上一致，其 Fourier 变换由 \(\min(1,|\xi|^{-1},B|\xi|^{-2})\) 控制，故 \(L^1\) 代价 \(O(\log(2B))\)。这些对数 Fourier 相位放进一变量系数。以下所截断的 \(\xi,\xi'\) 是另一处 Fourier 分离，即 \((\mathrm{Sp}.2)\) 的变量。

Type II 中按 \(s=(d,P_*)\) 分组，令 \(P=P_*/s\)。Cauchy–Schwarz 后固定一对短因子 \(d_i'=d_i/s\)，写
\[
d_1'=g\alpha,\quad d_2'=g\beta,\quad (\alpha,\beta)=1,\qquad q=g\alpha\beta,\qquad T=D/(sg).
\]
于是 \((P,q)=1\)，且两个模数的最小公倍数为 \(qm\)。内层频率的差为 \(\Delta=\beta h_1-\alpha h_2\)。令
\[
A_\Delta=\sum_{\beta h_1-\alpha h_2=\Delta}w_{h_1}\overline{w_{h_2}}, \quad |w_h|\ll1,\quad |h|\asymp J,\qquad R=1+J/T.
\]
同一纤维的两点相差 \((\alpha,\beta)\) 的整数倍，故每条纤维有 \(O(R)\) 个点。全部输入对有 \(O(J^2)\) 个。在固定符号、\(V\le|\Delta|<2V\) 的块上，
\[
V\ll JT,\qquad \|A_V\|_2^2\ll \min(J^2R,VR^2). \tag{1}
\]
对外层变量作模 \(qm\) 的 Poisson，得到因子 \(A/(qm)\) 和 \(S(P\Delta,k;qm)\)，其中原始几何尺度为
\[
C=qM,\qquad K=C/A.
\]
\(\Delta=0\) 的纤维在给定 \(g,\alpha,\beta\) 时有 \(O(J/T)\) 个点，按 \(g\) 求和给 \(O(JD/s\cdot\log(2N))\)。归一化、开方后给 \(F_{\rm diag}=(j-t)/2\)。对 \(\Delta\ne0,k=0\)，用 Ramanujan 界和上述 gcd 平均，先对 \(m\) 得 \(N^\varepsilon(q,\Delta)/q\)。再用
\[
\frac{(q,\Delta)}q\le \frac{(g,\Delta)}g\frac{(\alpha,h_1)}\alpha\frac{(\beta,h_2)}\beta.
\]
先固定 \(\alpha,\beta,h_1,h_2\) 平均 \(g\)，再平均 \(\alpha,\beta\)，总量为 \(N^\varepsilon J^2\)。插回 \(A/(qm)\) 的外部因子和 Cauchy–Schwarz 成本后，得到 \(F_0=j-t/2-b/2\)。以下只处理 \(\Delta k\ne0\)。

## 2. 光滑 \(k\) 分块、Fourier 尾及高谱

取下降的光滑函数 \(\vartheta\)，在 \(x\le1\) 时为 \(1\)，在 \(x\ge2\) 时为 \(0\)。令 \(\psi_2(x)=\vartheta(x)-\vartheta(2x)\)。望远镜求和给 \(\sum_{K'\in 2^{\mathbb Z}}\psi_2(x/K')=1\) 对 \(x>0\) 成立。分开 \(k\) 的符号后，保留整块 \(K'\ll KN^\chi\)。被舍弃的块由 \(\widehat W_A(kA/(qm))\) 的 Schwartz 衰减控制。每个保留块的 \(k\) 系数是
\[
\psi_2(k/K')e(k\xi'/K')\qquad(k>0).
\]
导数作用在固定包络 \(\psi_2\) 上，平移载频保留在相位中。

设 \(X=4\pi\sqrt{PVK'}/C\)，即逆迹公式的 Bessel 尺度。原稿的变换 \(F(u,v,z)=\sqrt{uv}\,W(u,v,\sqrt{uv}/z)/z\) 在固定正紧盒上光滑。对 \(u,v\) 各分部积分 \(B_1\) 次并对核变量求 \(\ell\) 阶导，得
\[
X^\ell|\phi^{(\ell)}_{\xi,\xi'}| \ll_{B_1,\ell} M_{2B_1+\ell+4}(W) (1+|\xi|)^{-B_1}(1+|\xi'|)^{-B_1}. \tag{2}
\]
此处 \(W\) 的 Poisson 因子为 \(\widehat W_A(\pm(K'/K)v/w)\)。每次求导至多增加一个 \(K'/K\) 幂，可用 \(\widehat W_A\) 的额外 Schwartz 衰减消去。其余因子和插入的截断均在固定紧盒上，故任一固定阶 \(D\) 有 \(M_D(W)\ll_D1\)。

归一化系数后，可取 \(N^{100}\) 为原稿几何式各平凡计数、大筛算术因子及外部因子的粗上界。例如 \(P\le N\)、\(C\ll N^2\)、\(V\ll N^2\)、\(K'\ll N^3\)、\(|A_\Delta|\ll N^2\)、\(\|A\|_2\ll N^3\)、\((K')^{1/2}\ll N^{3/2}\)；在最坏原始级别 \(q_0=1\) 时两项大筛密度的平方根乘积至多为 \((1+\sqrt P/q_0)^{1/2}(1+VK'/q_0)^{1/2}\ll N^{11/4}\)，且提升因子满足 \((q_0/q)\sqrt{uv}\le1\)，连同级别、提升、Möbius 提取与外层变量求和，\(N^{100}\) 留有充足余量。用 \(|S|\le qm\) 和 (2) 的 \(\ell=0\) 式，两个 Fourier 尾的总绝对值为
\[
\ll M_{2B_1+4}(W)N^{100-(B_1-1)\rho}.
\]
取 \(B_1=2+\lceil 220/\rho\rceil\)，即得 \(O(N^{-100})\)。

令 \(Q_*=N^\rho\)，并取 \(\zeta+\chi\le\rho/2\)。由 \(PVK'/C^2\ll N^{\zeta+\chi}\)，有 \(X\ll N^{\rho/4}\)，且 \(X^{\pm1}\le N^{O(1)}\)。原稿 \((\mathrm{Sp}.8)\) 对偶数 \(A_1=2m\) 用到 \(\phi\) 的 \(A_1+1\) 阶导数。配合 (2)，分离后权函数 \(W\) 的导数预算可统一取
\[
D_W=2B_1+A_1+5.
\]
在谱参数或全纯权重 \(T_*\asymp U\ge Q_*\) 的层上，两次大筛的平方根合计至多提取 \(U^{2+1/2}\)，保留原来的算术因子。对二进层求和时，\((\mathrm{Sp}.8)\) 给出的完整额外因子至多为
\[
\ll_{A_1}\frac{1+|\log X|}{1+X}(1+X)^{A_1}Q_*^{\,5/2-A_1}
\ll_{A_1} (1+|\log X|)N^{(5/2-3A_1/4)\rho}
\ll_{A_1,\rho} N^{-A_1\rho/2}\qquad(A_1\ge 12),
\]
其中 \(A_1\ge12\) 时 \((5/2-3A_1/4)\rho\le -A_1\rho/2-\rho/2\)，多出的 \(N^{-\rho/2}\) 足以吸收 \(1+|\log X|\)（隐含常数可依赖固定 \(\rho\)）。取 \(A_1\) 为不小于 \(\max(12,500/\rho)\) 的最小偶数，足以抵消上述粗多项式成本并将高谱尾压至 \(O(N^{-100})\)。例外谱全部留在低谱内。平衡情形的 \(\rho\) 可以只依赖 \(\eta\)，原因见第 7 节，从而固定导数预算 \(D_W=D_W(\eta)\) 亦仅依赖固定 \(\eta\)（而两处 Poisson 尾所需的 Schwartz 衰减阶数仍可自由随 \(\chi,\zeta\) 调整）。

## 3. 正权前向迹公式及核界

写 \(\nu=7/64\)，取 \(m_0=0\) 已足够。更一般地，对任意固定 \(m_0\ge0\) 取
\[
h(t)=\frac{\exp(1)}{\prod_{m=0}^{m_0}((m+1/2)^2-\nu^2)} e^{-(t/Q_*)^2}\prod_{m=0}^{m_0}(t^2+(m+1/2)^2).
\]
它是偶整函数，在任意固定水平带内快速衰减。对实数 \(|t|\le Q_*\)，高斯因子至少为 \(e^{-1}\)。对 \(t=ir\)、\(|r|\le\nu\)，高斯因子至少为 \(1\)，且每个线性因子至少为归一化分母中的对应因子。因此这两段上 \(h\ge1\)。在整条实轴及 \(|r|\le1/2\) 的酉互补区间上 \(h\ge0\)，且 \(h(\pm i/2)=0\)。常数函数在正整数 Fourier 指标处没有贡献。

在 \(\Gamma_0(q_0)\)、平凡中心特征、尖点 \((\infty,\infty)\) 处，Humphries Thm 2.3 用原稿的 \(R\) 写为
\[
\begin{aligned}
&4\pi\sum_F \frac{h(t_F)}{\cosh(\pi t_F)} R_F(m)\overline{R_F(n)} +\sum_{\mathfrak a}\int_{\mathbb R}h(t) R_{\mathfrak a}(m,t)\overline{R_{\mathfrak a}(n,t)}\,dt\\
&=\delta_{m,n}\frac1\pi\int_{\mathbb R}t h(t)\tanh(\pi t)\,dt +\sum_{q_0\mid c}\frac{S(m,n;c)}c \phi_+(4\pi\sqrt{mn}/c),\\
&\hspace{20mm}\phi_+(y)=2i\int_{\mathbb R} J_{2it}(y)\frac{t h(t)}{\cosh(\pi t)}\,dt .
\end{aligned} \tag{3}
\]
指标 \(m,n>0\)。对固定偶权 \(\kappa\ge2\)，Petersson 公式在同一归一化下为
\[
\sum_F R_F(m)\overline{R_F(n)} =(\kappa-1)\left(\delta_{m,n} +2\pi i^{-\kappa}\sum_{q_0\mid c}\frac{S(m,n;c)}c J_{\kappa-1}(4\pi\sqrt{mn}/c)\right). \tag{4}
\]
这里 \(\kappa-1\) 来自 \(\Gamma(\kappa)/\Gamma(\kappa-1)\)。将 (3) 作用在任意复系数序列的平方和上，连续项非负，故可略去；同样可用全空间支配新形式子集。(4) 对每个 \(\kappa\) 应用后再求和。两式的对角项系数以及偶权求和成本均为 \(Q_*^{O(1)}\)。

以下 \(d_y=y\partial_y\)，\(Q=Q_*\)，\(j_0\) 表示固定导数阶。

**小 \(y\)。** 在 (3) 中将积分线下移到 \(t=x-i\)。经过的极点 \(t=-i/2\) 被 \(h\) 的零点消去。此时 \(J\) 的阶为 \(2+2ix\)。在其幂级数中提取 \(1/\Gamma(3+2ix)\)，余下的分母用 Gamma 递推逐项控制。固定带内 Stirling 估计中的 \(e^{\pi |x|}\) 被 \(1/\cosh(\pi(x-i))\) 消去。对 \(d_y^{j_0}\)，级数第 \(l\) 项至多增加 \(|2+2ix+2l|^{j_0}\)。余下的高斯矩有界于 \(Q^{C+j_0}\)，其中 \(C\) 固定。这些估计也在移线的竖边上适用。因此
\[
|d_y^{j_0}\phi_+(y)|\ll_{j_0} Q^{C+j_0}y^2\quad(0<y\le1).
\]
对全纯核直接使用整数阶级数，得 \(|d_y^{j_0}J_{\kappa-1}(y)|\ll_{j_0}Q^{C+j_0}y^{\kappa-1}\)。特别地，\(\kappa=2\) 可用 \(y^1\)。

**振荡分解及中间区。** 将 (3) 按 \(t\mapsto-t\) 对称化，用原稿给出的 \(J\) 与 \(K(\pm iy)\) 的连接公式，得到
\[
\phi_+(y)=\frac1\pi\sum_{\pm}\int_{\mathbb R} e^{\pm iy\cosh v}F(v)\,dv,\qquad F(v)=\int_{\mathbb R} t h(t)\tanh(\pi t)e^{2itv}\,dt .
\]
可先用 \(K_{2it}(\delta\pm iy)\)、\(\delta>0\) 作 Fubini，再令 \(\delta\downarrow0\)。在 \(v\) 积分的两端，对 \(e^{-(\delta\pm iy)\cosh v}\) 分部积分一次即得一致的 \(O(1+(1+|t|)/y)\) 控制，足以在 \(t\) 积分中取极限。对 \(F\) 作 Fourier 分部积分得到 \(\sup_v(1+|v|)^B|F^{(j_0)}(v)|\ll_{B,j_0}Q^{C+j_0}\)。置 \(w=2\sinh(v/2)\)，便有 \(\cosh v=1+w^2/2\)。新振幅 \(a(w)=F(2\,\operatorname{arsinh}(w/2))/\sqrt{1+w^2/4}\)。其普通导数及 \((w\partial_w)^{j_0}\) 可由上式控制，并具有足以积分的尾界。令 \(z=\sqrt y\,w\)，即得到
\[
\phi_+(y)=y^{-1/2}\sum_\pm e^{\pm iy}\psi_\pm(y), \qquad |y^{j_0}\partial_y^{j_0}\psi_\pm(y)| \ll_{j_0}Q^{C+j_0}\quad(y\ge1). \tag{5}
\]
具体地，\(d_y\) 作用在 \(a(z/\sqrt y)\) 上等于 \(-w\partial_w/2\)。在 \(|z|\ge1\) 对 \(e^{\pm iz^2/2}\) 分部积分一次，用到的振幅由 \(a,wa'\) 控制，所得 \(z^{-2}\) 可积。若需要任意固定阶的渐近展开，Fresnel 公式将 \(\psi_\pm\) 写成 \(\widehat a(\xi)\) 对 \(e^{\mp i\xi^2/(2y)}\) 的积分，此处用角频率 Fourier 约定。Taylor 展开至 \(L-1\) 阶，余项由 \(y^{-L}\int |\xi|^{2L}|\widehat a(\xi)|\,d\xi\) 控制。该矩由 \(a\) 的有限阶 \(L^1\) 导数控制。

对 \(J_{\kappa-1}\)，从整数阶的周期积分出发，在 \(\sin v=\pm1\) 的两个驻点附近取固定截断，并以 \(\sin v=\pm(1-w^2/2)\) 为精确坐标。前面的 Fresnel 论证适用，振幅导数成本为 \(O_{j_0}(Q^{C+j_0})\)。剩余区的 \(|\cos v|\) 有正下界。将其并入一个符号时，对 \(y\) 求 \(j_0\) 阶导后作 \(j_0+1\) 次 \(v\) 分部积分，仍得 (5) 型符号界。故 (5) 覆盖所需的大 \(y\gg Q_*^2N^{2\rho}\) 区，也给出了中间区 \(1\le y\ll Q_*^2N^{2\rho}\) 的原始核导数界 \(O_{j_0}(Q^{C+j_0}(1+y)^{j_0})\)。

## 4. 原始谱平方的切分及双 Poisson

原稿 \((\mathrm{Sp}.10)\)–\((\mathrm{Sp}.15)\) 允许在 \(q_0\mid q\) 的本原新形式上，分别用 \(u,v\mid q/q_0\) 表示两侧提升。因 \((P,q)=1\)，左指标的整除条件化为 \(u\mid \Delta\)。从 \(P\) 中作 Möbius 提取后，固定 \(r_M\mid P\)，第一大筛作用于单指标 \(P/r_M\)。Cauchy–Schwarz 的第二个平方是合并 Hecke 序列的谱平方。合并来自 \(\lambda(l)\lambda(k)=\sum_{e\mid(l,k),(e,q_0)=1}\lambda(lk/e^2)\)。固定 \(e\) 时设
\[
X_e=\frac{V}{ur_Me},\quad L_e=\frac{K'}{ve},\quad a_m=A_{ur_Me m},\quad d_e(n)=\sum_{m k=n} a_m\psi_2(k/L_e)e(k\xi'/L_e). \tag{6}
\]
这里 \(A\) 系数可含 \(\xi\) 的单位相位，故 (1) 仍成立。由每个 \(n\) 至多有 \(\tau(n)\) 个分解，且 \(k\) 的采样点有 \(O(L_e)\) 个，
\[
\|d_e\|_2\ll_\varepsilon N^\varepsilon L_e^{1/2}\|a\|_2 .
\]
又由 Cauchy–Schwarz 及每个 \(A_{ur_Mm}\) 至多被 \(\tau(m)\) 个 \(e\) 抽取，
\[
\sum_e L_e^{1/2}\|A_{ur_Me\cdot}\|_2 \ll_\varepsilon N^\varepsilon(K'/v)^{1/2}\|A_{ur_M\cdot}\|_2. \tag{7}
\]

**情形 A，\(q_0\le2X_1\)。** 对合并序列直接用原稿 Lemma H。支撑为 \(n\ll VK'/(uvr_M)\)。提取谱窗的多项式因子后，两个平方分别由
\[
1+\frac{\sqrt{P/r_M}}{q_0},\qquad \left(1+\frac{VK'}{uvr_Mq_0}\right) \frac{K'}v\|A_{ur_M\cdot}\|_2^2 \tag{8}
\]
控制，均容许 \(N^\varepsilon\)。谱项外仍乘原稿的提升因子 \((q_0/q)\sqrt{uv}\)。公式 (6)–(8) 保留了 \(e,r_M,u,v,q_0\) 的依赖。由于走原稿的完整逆谱求和，这一情形无需付新低谱估计的 \(N^{O(\rho)}\)。

**情形 B，\(q_0>2X_1\)。** 设 \(U_e=L_eX_e/q_0=U_1/e^2\)。若 \(e>\sqrt{U_1}\)，所有这类 \(d_e\) 的和支撑于 \(n\ll q_0\)。Lemma H 在低谱上给 \(N^\varepsilon(Q_*^2+1)(K'/v)\|A_{ur_M\cdot}\|_2^2\)，其中用 (7) 控制了合并序列的范数。这就是提取谱窗因子后的纯对角线估计。余下的 \(e\) 有 \(U_e\ge1\)，逐个估计平方范数，再在范数外使用 Minkowski。

现固定这类 \(e\)，写 \(L=L_e\)、\(X_1'=X_e\)，并取 \(m,m'\in[X_1',2X_1')\)。前向公式中的指标为 \(mk,m'k'\)。展开 Kloosterman 和 \(S(mk,m'k';c)=\sum_{d_0\bmod c}^* e_c(mk\overline{d_0}+m'k'd_0)\)，对 \(k,k'\) 作普通二维 Poisson 求和（设原始对偶整数频率为 \(j_1,j_2\)）。由于第二个 \(k'\) 权被共轭，采用混合 Fourier 约定 \(\mathcal W(A,B)=\iint W(x,y)e(-Ax+By)\,dx\,dy\)，则对原单位 \(d_0\bmod c\) 有
\[
A=L(j_1-m\overline{d_0}/c)-\xi',\qquad B=L(m'd_0/c-j_2)-\xi',
\]
即对应 \(r=cj_1-m\overline{d_0}\equiv -m\overline{d_0}\pmod c\) 与 \(s=m'd_0-cj_2\equiv +m'd_0\pmod c\)。在模 \(c\) 单位和内作显式替换 \(d=-d_0\bmod c\)（保持 Kloosterman 单位和不变），双频率即满足
\[
r\equiv m\bar d\pmod c,\qquad s\equiv -m'd\pmod c, \qquad c=q_0\ell. \tag{9}
\]
此时 Poisson 给出的积分参数恰为 \((Lr/c-\xi',\,Ls/c-\xi')\)，外部因子为 \(L^2/c\)（每个变量的 Poisson 因子 \(L\) 与迹公式中 \(1/c\) 的乘积）。因为 \(c\ge q_0>2X_1\ge2X_1'>m,m'>0\)，由 (9) 可知 \(r,s\) 均非零。

设 \(d_1=(m,c),d_2=(m',c),d_*=(m,m',c)\)。将两个同余分别除以 \(d_1,d_2\)，再在模 \((c/d_1,c/d_2)=cd_* /(d_1d_2)\) 下相乘，得
\[
rs+mm'=cd_* z',\qquad z'\in\mathbb Z. \tag{10}
\]
两个同余各自确定 \(d\) 模 \(c/d_1\) 和 \(c/d_2\) 的类，若相容则确定其模 \(c/d_*\) 的类。因此每对 \((r,s)\) 至多有 \(d_*\) 个单位提升。对实际留下的频率，\(cd_*z'-mm'=rs\ne0\)。这里的非零断言以 (9) 为前提。

## 5. 大自变量的平移驻相及中小自变量的频率盒

令 \(M_1=\sqrt{mm'}\asymp X_1'\)，\(\Omega=LM_1/c\)，并写 \(\lambda_*=c\xi'/L\)、\(\widetilde r=r-\lambda_*\)、\(\widetilde s=s-\lambda_*\)。在 (5) 的两支中，双 Poisson 积分的相位为
\[
\frac Lc\bigl(\pm 2M_1\sqrt{xy}-\widetilde r x+\widetilde s y\bigr). \tag{11}
\]
以下使用形如 \(N^{C\rho}\) 的容差，其中 \(C\) 为绝对常数。每次分部积分增加的符号导数成本至多为 \(Q_*^{O(1)}\)。要求总误差为 \(O(N^{-100})\) 时，可把分部积分次数固定为充分大的 \(O(1/\rho)\)。该次数仅影响误差常数和所需的固定导数阶。

在大自变量区 \(\Omega\gg Q_*^2 N^{2\rho}\)，(11) 的驻点要求 \(\widetilde r,\widetilde s\) 分别与正负两项的符号及大小匹配。具体地，若任一频率的符号不符，或其绝对值离开由固定 \(x,y\) 支撑决定的 \(\asymp M_1\) 区间，相应一阶导数下界为 \(\gg\Omega+(L/c)|\widetilde r|\) 或 \(\gg\Omega+(L/c)|\widetilde s|\)。其高阶相位导数为 \(O_i(\Omega)\)。只在该变量分部积分便得任意固定阶衰减。为使误差在频率上可和，可先用原始核导数界对远盒分部积分，留下一个固定多项式大小的频率盒。因为 \(c\le N^{1000}\) 时全部尺度及倒数为固定多项式，这一步和盒内剔除的误差均可取为 \(O(N^{-100}L\|a\|_2^2)\)。大模数的独立处理见下一节。

在匹配区置 \(y=xw^2\)，Jacobian 为 \(2xw\)。设 \(w_0=\mp M_1/\widetilde s\)。相位准确化为
\[
\Psi(x,w)= \frac{Lx\widetilde s}{c}(w-w_0)^2 -\frac{Lx}{c\widetilde s}(\widetilde r\widetilde s+M_1^2). \tag{12}
\]
设 \(\delta_w^2=|\widetilde r\widetilde s+M_1^2|/|\widetilde s|^2\)。当失谐量非零时，用以 \((w-w_0)/\delta_w\) 为自变量的光滑单位分解切成两区：
- 在 \(|w-w_0|\le\delta_w/2\)，有 \(|\partial_x\Psi|\gg\Omega\delta_w^2\) 且 \(\partial_x^2\Psi=0\)。截断与 \(x\) 无关，只在 \(x\) 中分部积分 \(B\) 次，至多得到 \(Q_*^{C+B}\Omega^{-1/2}(\Omega\delta_w^2)^{-B}\)。
- 在 \(|w-w_0|\ge\delta_w/4\)，有 \(|\partial_w\Psi|\gg\Omega |w-w_0|\)。对截断求导每阶至多付 \(\delta_w^{-1}\)。在 \(|w-w_0|\asymp d\ge\delta_w/4\) 的区间，逆相位导数及其第 \(i\) 阶导数由 \(O_i(\Omega^{-1}d^{-1-i})\) 控制。一次分部积分至多付 \(O(Q_*^C/(\Omega d^2))\)，在该区只对 \(w\) 反复分部积分。对这些区间求和保留 \(Q_*^{O(B)}\Omega^{-1/2}(\Omega\delta_w^2)^{-B}\) 型界。

由此可只保留 \(\Omega\delta_w^2\ll N^{C\rho}\) 的频率。要看清平移后的区间，设 \(z=(rs+M_1^2)/c\)。固定 \(s\ne0\) 后，代入 \(r=(cz-M_1^2)/s\) 给出
\[
\widetilde r\widetilde s+M_1^2 =\frac{c(s-\lambda_*)}{s}(z-z_0(s)),\qquad z_0(s)=\frac{\lambda_*}{c} \left(s-\frac{M_1^2}{s-\lambda_*}\right).
\]
在匹配区 \(|s|\asymp|s-\lambda_*|\asymp M_1\)，因为 \(|\lambda_*|/M_1\le N^\rho/\Omega\)。故
\[
\Omega\delta_w^2\asymp \frac L{M_1}|z-z_0(s)|,\qquad |z_0(s)|\ll N^\rho M_1/L .
\]
于是保留频率落在各自的宽度 \(O(N^{C\rho}M_1/L)\) 的移位区间内，且全体落在同数量级的以零为中心的单一区间内。区间内，对 \(w\) 的二次相位积分给 \(\Omega^{-1/2}\)。例如，对任意子区间的纯二次相位积分先作 \(\sqrt\Omega\) 缩放，再在缩放坐标绝对值大于 \(1\) 处作一次分部积分，其原函数即有 \(O(\Omega^{-1/2})\) 的一致界。对振幅作一次 Stieltjes 分部积分，成本是其上确界加一阶全变差。由 (5) 振幅本身为 \(Q_*^{O(1)}\Omega^{-1/2}\)。因此双积分为 \(O(Q_*^{O(1)}\Omega^{-1})\)。

在中小自变量区，原始核的尺度导数估计直接适用。对两个变量分部积分，保留
\[
|r|,|s|\ll N^{C\rho}c/L.
\]
例如中间区每阶至多付 \(Q_*(1+\Omega)\ll N^{5\rho}\)，取盒的放大因子 \(N^{8\rho}\) 即可使任意固定阶尾可和。小 \(y\) 的积分估计保留 \(\Omega^\sigma\)，其中 Maass 取 \(\sigma=2\)，全纯可统一取 \(\sigma=1\)。此盒给
\[
|z|\ll N^{C\rho}c/L^2,
\]
因为 \(|rs|/c\ll N^{O(\rho)}c/L^2\)，且 \(M_1^2/c=\Omega^2 c/L^2\) 在中间区也由同一数量级控制。

## 6. 非单位 gcd 平均与 \(S_2^{\rm new}\)

令 \(D_0=(m,m')\)。先对 \(\ell\asymp H\) 平均，有
\[
\sum_{\ell\asymp H}(D_0,q_0\ell) \le(D_0,q_0)\sum_{\ell\asymp H}(D_0,\ell) \ll H\tau(D_0)(D_0,q_0).
\]
由于 \(q_0\mid g\alpha\beta\)，余下的 gcd 至多为 \(g(D_0,\alpha\beta)\)。若 \(d\mid\alpha\beta\)，唯一写成 \(d=d_\alpha d_\beta\)，其中 \(d_\alpha\mid\alpha,d_\beta\mid\beta\)。由 \(d\mid m\) 得 \(d\mid ur_Me m=\beta h_1-\alpha h_2\)，于是 \(d_\alpha\mid h_1,d_\beta\mid h_2\)。两变量都非零且在固定 \(J\) 盒内，故这样的对数为 \(O(J^2/d)\)。展开 \((D_0,\alpha\beta)\) 的除数和，得到
\[
\begin{aligned}
\sum_{\ell\asymp H}\sum_{m,m'} |a_m a_{m'}|(m,m',q_0\ell) &\ll_\varepsilon N^\varepsilon gH \sum_{d\mid\alpha\beta}\varphi(d) \left(\sum_{d\mid m}|a_m|\right)^2 \\
&\ll_\varepsilon N^\varepsilon gH J^4 .
\end{aligned} \tag{13}
\]
最后一步用 \(\sum_{d\mid\alpha\beta}\varphi(d)/d^2\le \tau(\alpha\beta)\)，并将固定数量的除数损失分配给 \(\varepsilon\)。

若有效区间的 \(z\) 宽度为 \(D_z\)，则 (10) 给 \(O(1+D_z/d_*)\) 个 \(z'\)。对每个有效 \(z'\)，非零整数 \(cd_*z'-mm'\) 至多有 \(N^\varepsilon\) 对有符号因子。再乘每对频率至多 \(d_*\) 个单位提升，所得计数为
\[
\ll_\varepsilon N^\varepsilon(d_*+D_z).
\]
因此只在常数项上应用 (13)。长度项使用 \(\sum_m|a_m|\ll J^2\)。

在 \(c\asymp q_0H\) 的大自变量层，以 \(D_z\ll N^{C\rho}M_1/L\)、积分界 \(\Omega^{-1}\) 及外因子 \(L^2/c\) 相乘，得到
\[
\ll_\varepsilon N^{\varepsilon+O(\rho)}J^4 \left(gH L/X_1'+H\right).
\]
大自变量层有 \(H\ll U_e\)。对层求和得 \(N^{\varepsilon+O(\rho)}J^4(gL^2/q_0+U_e)\)。

中小自变量层使用 \(D_z\ll N^{C\rho}c/L^2\)，相应贡献为
\[
\ll_\varepsilon N^{\varepsilon+O(\rho)} J^4 \left(gL^2/q_0+H\right)\min\{1,(U_e/H)^\sigma\}. \tag{14}
\]
对于 \(H\le U_e\)，只有 \(H\gtrsim U_eN^{-O(\rho)}\) 可能在中小区，且每层已由目标界控制。对于 \(H\ge U_e\)，若 \(\sigma>1\)，两项均可按几何级数求和。若 \(\sigma=1\)，式 (14) 的第二项每层为 \(U_e\)，到 \(c\le N^{1000}\) 只有 \(O(\log N)\) 层。

对 \(c>N^{1000}\) 在双 Poisson 之前用 Weil 界。所有合并指标 \(h,h'\) 为固定多项式大小，而核有 \(Q_*^{O(1)}\sqrt{hh'}/c\) 的小自变量界。取 \(\tau(c)\ll c^{1/8}\)，每对指标的绝对尾由
\[
\ll Q_*^{O(1)}\sqrt{hh'}(h,h')^{1/2} \sum_{c>N^{1000}}c^{-11/8}
\]
控制，和为 \(O(N^{-375})\)。指标计数和 \(\sum_m|a_m|\le O(\sqrt{X_1'}\|a\|_2)\) 表明，整个尾小于 \(N^{-100}L\|a\|_2^2\)。这一步也覆盖 \(\kappa=2\)。

对角项由 \(\|d_e\|_2^2\ll N^\varepsilon L\|a\|_2^2\) 控制。将其与上述几何项合并，得到所需的低谱平方范数界
\[
S_2^{\rm new}(e)\ll_\varepsilon N^{\varepsilon+O(\rho)} \left( \frac{K'}{ve}\|A_{ur_Me\cdot}\|_2^2 +J^4\frac{K'V}{uvr_Me^2q_0} +J^4\frac{g(K')^2}{v^2e^2q_0} \right). \tag{15}
\]
对角项开方后用 (7)。其余两项开方后恰各有 \(e^{-1}\)，可在谱范数外用 Minkowski 求和，损失 \(O(\log N)\)。

## 7. 全参数指数证书

以下每个 \(E\) 都是归一化三线性和的指数。列出 \(4E\) 便于核算两层平方根。写
\[
\begin{gathered}
s=N^S,\quad g=N^G,\quad q=N^Q,\quad q_0=N^{Q_0}, \quad u=N^U,\quad v=N^{V_d},\quad r_M=N^{R_M},\\
x=\log_N V,\quad k=\log_N K',\quad Q=2t-2S-G,\quad x_0=j+t-S-G,\quad k_0=b+t-a-2S-G,\\
R_f=(j-t+S+G)_+,\qquad m_2=\min(2j+R_f,x+2R_f),\\
D_1=((p-S)/2-Q_0)_+,\qquad B_1'=(2(Q+b-t)-(p-S)-x-k)_+.
\end{gathered}
\]
除定比移位外，\(S+G\le t,\ 0\le x\le x_0,\ 0\le k\le k_0+\chi,\ Q_0+U,Q_0+V_d\le Q,\ R_M\ge0\)。旧第一大筛的实际密度为 \(((p-S-R_M)/2-Q_0)_+\le D_1\)。例外谱由逆核付 \(N^{\nu B_1'}\)，普通离散谱可用同一上界。

一组固定 \(s\)、处于 \(N^G\) 二进区间的 \(g\)，有 \(O(D^2/(s^2N^G))\) 对短因子，已计入该区间内的 \(g\) 数。外部归一化为 \(AM\cdot A/(AB)^2=1/(DB)\)，故以下共有前缀 \(\mathcal B=2(t-b-2S-G)\)。每对短因子的本原级别、提升及 \(r_M\) 选取数是 \(N^\varepsilon\)，故可逐项取旧、新估计的较小者。

**连续谱。** 原稿 \((\mathrm{Sp}.11)\) 提取 Hecke 指标后，Eisenstein 乘子由除数函数控制。分别对两序列用连续谱大筛，密度为 \((1+V/q)^{1/2}(1+K'/q)^{1/2}\)，无例外谱因子。因此
\[
4E_{\rm cont}\le \mathcal B+2j+R_f+k+(x-Q)_++(k-Q)_+.
\]
代入 \(x_0,k_0\)，用 \(j\le t\) 得 \(R_f\le S+G\)、\((x_0-Q)_+\le S\)、\((k_0-Q)_+=(b-a-t)_+\)。舍去净余的非正 \(S,G\) 项，得
\[
4E_{\rm cont}\le 2j+3t-a-b+(b-a-t)_+.
\]
对 \(j,t\) 递增，故在 \(j=c_*,t=b/2\) 至多为 \(a+5b/2-2p+(b/2-a)_+\)。在目标父块 \(b_0<3/5\)，保留子块有 \(a\ge1-b_0-\zeta\)、\(b\le b_0\)，故 \(b/2<a\)。从而这一界至多为 \(4L_1(p;a,b)\)，因为 \(b/2-c_*>0\)，而 \(L_1\) 的其余两项均非负。

**离散谱的算术行。** 由 (8)、(15)、提升因子 \((q_0/q)\sqrt{uv}\) 和例外谱因子，令
\[
F=\mathcal B+2(Q_0-Q)+U+V_d+D_1+2\nu B_1'.
\]
- 共同对角行：\(4E - F = k - V_d + m_2\)
- 旧密度行：\(4E - F = k - V_d + m_2 + x + k - U - V_d - R_M - Q_0\)
- 新长度项：\(4E - F = 4j + k + x - U - V_d - R_M - Q_0\)
- 新 gcd 项：\(4E - F = 4j + G + 2k - 2V_d - Q_0\)

**共同对角行。** 由 \(U\le Q-Q_0\)，\(2(Q_0-Q)+U+D_1\le((p-S)/2-Q)_+\)。对 \(k\) 的斜率至少为 \(1-2\nu>0\)，可置 \(k=k_0\)。此时 \(B_1'=(c_*-j+x_0-x)_+\)。函数 \(m_2+2\nu B_1'\) 在 \(x=2j-R_f\) 前递增，之后递减，且此点在 \([0,x_0]\) 内。因为 \(x_0-(2j-R_f)=(t-S-G-j)_+\)，代入并用 \(R_f\le S+G\)，得
\[
4E_{\rm diag}\le 2j+3t-a-b+(p/2-2t)_+ +2\nu(c_*-j)_++2\nu(t-j)_+ . \tag{16}
\]
具体地，密度改为 \((p/2-2t)_+\) 至多回补 \(3S/2+G\)，加上 \(R_f\le S+G\) 后，净余的 \(S,G\) 系数仍非正。式 (16) 对 \(j,t\) 都递增，角点处等于 \(4L_1(p;a,b)\)。

**\(Q_0\le(p-S)/2\) 的旧密度行。** 此时 \(Q_0+D_1=(p-S)/2\)。取 \(m_2\le2j+S+G\)，然后将 \(x,k\) 增至 \(x_0,k_0\)，因为增加的线性系数分别为 \(1,2\)，均大于 \(2\nu\)。代入后剩余的 \(S,G\) 项为 \(-9S/2-2G\)，并可略去 \(-V_d-R_M\)。暂取精确尺度 \(j\le c_*,\ k\le k_0\) 得
\[
4E_{\rm old,dens} \le3j+t-2a+p/2+2\nu(c_*-j)_+ \le (2a+7b-5p)/2 . \tag{17}
\]
第二个不等式取 \(j=c_*,t=b/2\)；恢复 \(j\le c_*+\zeta,\ k\le k_0+\chi\) 及定比二进移位时，总误差至多附加 \(+O(\zeta+\chi+1/\log N)\)。此行始终用完整的旧逆谱估计。

**\(Q_0>(p-S)/2\) 且处于情形 A。** 此时 \(D_1=0\)，且 \(Q_0\le x-U-R_M+O(1/\log N)\le x+O(1/\log N)\)。将它代进旧密度行，余下的 \(2x+2k+2\nu B_1'\) 对 \(x,k\) 递增。代入上端点并用 \(R_f\le S+G\)，净余至多 \(-5S-3G-U-V_d-2R_M\)，故（在精确尺度上，加截尾与二进移位时付 \(+O(\zeta+\chi+1/\log N)\)）
\[
4E_{\rm old,dens}\le4j+2t-2a+2\nu(c_*-j)_+ . \tag{18}
\]

**\(Q_0>(p-S)/2\) 且处于情形 B。** 新长度项中 \(Q_0-2Q\le-Q\)。代入 \(x_0,k_0\) 后，净余项为 \(-5S-3G-R_M\)，于是（暂取 \(j\le c_*,\ k\le k_0\)，恢复截尾与二进移位时付 \(+O(\zeta+\chi+1/\log N)\)）
\[
4E_{\rm new,length}\le 5j+2t-a-b+2\nu(c_*-j)_+ \le 4a+5b-5p. \tag{19}
\]
新 gcd 项用 \(Q_0+U\le Q\)、\(V_d\ge0\)。对 \(k\) 递增，置 \(k=k_0\)。因 \(x\ge0\)，有 \(B_1'\le(c_*+t-S-G)_+\)。净余项至多 \(-6S-2G-V_d\)，从而这一行和 (18) 均由 \(4j+2t-2a+2\nu(c_*+t)_+\) 控制。对于任意保留子块，因 \(b\ge 1-a_0-\zeta+O(1/\log N)\) 且 \(c_*\ge -\zeta+O(1/\log N)\)，在充分小的 \(\zeta\) 下恒有 \(c_*+b/2>0\)，故在角点去正部合法，对应的齐次线性上界为
\[
J_{\rm extra}(p;a,b)=(2+2\nu)a+(5+3\nu)b-(4+2\nu)p. \tag{20}
\]
对 (20) 有恒等式
\[
J_{\rm extra}+(4+2\nu)p =\frac{2+4\nu}{9}(4a+5b)+\frac{5+\nu}{9}(2a+7b).
\]
在新父块的两条主分支直线的闭半平面内，在 \(p=1\) 得 \(J_{\rm extra}\le(-1+7\nu)/9=-5/192\)。对于 \(L_1\) 与短因子截止余量：当 \(p=1,\ b\ge1/2\) 时，
\[
256L_1=50a+153b-114,\qquad 50a+153b=\frac{22}{9}(4a+5b)+\frac{181}{9}(2a+7b),
\]
故在新主分支闭半平面内 \(L_1\le -11/2304\)；当 \(b\le1/2\) 时，\(a+b>1\) 迫使 \(a>1/2\)，由 \(5a+2b<4\) 直接得 \(L_1=(50a+89b-82)/256\le -15/512\) 且旧分支 \(L_2\le -3/80\)。同时 \(r_{\rm opt}\) 的两个候选值均严格大于 \(c_*\)：\(R_A-c_*=(4-5a-2b)/3>0\)，且 \(R_B-c_*=1-a-2b/3>0\)（在 \(a\ge1/2\) 用 \(5a+2b<4\)，在 \(a\le1/2\) 用 \(2a+7b<5\) 推出 \(b<3/5\)）。因此只要处于新分支父块内，(17)、(19)、(20)、\(L_1\) 及 \(r_{\rm opt}-c_*\) 均留有严格余量。对旧分支，用原稿旧全谱界，其主行 \(L_2\) 为 \(L_2=\frac a4+\frac{9b}8-\frac{3p}4+\frac{(p/2-b)_+}{4}\)。

**子块和截尾。** 对父块 \((a_0,b_0)\)，写 \(a=a_0-\lambda-\delta,\ b=b_0-\mu-\delta,\ p=1-\delta\)（\(\lambda,\mu,\delta\ge0\)）。对 \(r_{\rm opt}\) 的两个候选值，\(r-c_*\) 相对父块分别增加 \(\lambda+2\mu/3+2\delta/3\) 和 \(5\lambda/3+2\mu/3+\delta\)，故经收缩后在充分小的 \(\zeta\) 下恒保证 \(j<t\)。对 \(L_1,L_2\)，增量至多为 \(-\frac{25}{128}\lambda-\frac{89}{256}\mu-\frac{57}{256}\delta\) 与 \(-\frac{\lambda}{4}-\frac{7\mu}{8}-\frac{\delta}{2}\)。任一新仿射行 \(\alpha a+\beta b-\gamma p\) 中 \(\alpha,\beta>0,\alpha+\beta>\gamma\)，故变化量 \(-\alpha\lambda-\beta\mu-(\alpha+\beta-\gamma)\delta\le0\)。恢复 \(j\le c_*+\zeta\)、\(k\le k_0+\chi\) 以及定比二进移位时，先将各上界表达式自然延拓到实变量 \(j\)（覆盖 \(c_*<0\) 且 \(c_*\ge -\zeta+O(1/\log N)\) 的保留子块）；由正部函数的固定 Lipschitz 常数，全部角点界统一至多附加 \(+O(\zeta+\chi+1/\log N)\)。

**平衡点的显式节省。** 在 \(a_0=b_0=5/9-\eta\) 处，(17) 除以四得 \(-9\eta/8\)，(19) 除以四得 \(-9\eta/4\)。其余关键角点值为
\[
L_1=-\frac{11}{2304}-\frac{203}{256}\eta,\qquad \frac{J_{\rm extra}}4=-\frac5{768}-\frac{7+5\nu}{4}\eta,\qquad I_1=F_{\rm diag}=-\frac1{54}-\frac76\eta .
\]
当 \(0<\eta\le1/99\) 时，三个值均严格小于 \(-9\eta/8\)。达到 \(-9\eta/8\) 的 (17) 用完整旧谱和，只有 \(N^{\varepsilon+O(\zeta+\chi)}\) 损失。需要新低谱平方界的分支有严格余量，故可先按 \(\eta\) 固定 \(\rho\)，用余量支付 \(O(\rho)\)。再按给定的 \(\varepsilon\) 缩小 \(\zeta,\chi\)，即可保留所要求的 \(+\varepsilon\)。

## 8. 边界、外层 Poisson 与零频主项

对 \(p=1\)，上边界由下表给出（严格不等式，下边界为 \(b>1-a\)）：
- \(2/5<a\le 5/9\): \(b<(5-2a)/7\)
- \(5/9\le a\le 15/26\): \(b<(5-4a)/5\)
- \(15/26\le a\le 24/41\): \(b<(6-2a)/9\)
- \(24/41\le a<2/3\): \(b<(4-5a)/2\)

注意：对称化后严格集合差 \((\mathcal D_{\rm new}\cup \mathcal D_{\rm new}^{\rm swap})\setminus(\mathcal D_{\rm spec}\cup \mathcal D_{\rm spec}^{\rm swap})\) 是一个对称四边形，其右半边精确为
\[
\frac{6}{11}\le a<\frac{15}{26},\qquad \frac{6-2a}{9}\le b<\frac{5-4a}{5},\qquad b\le a,
\]
左半边为其关于 \(a=b\) 的反射；该集合包含原 V 形下沿的内部及点 \((6/11,6/11)\)，排除两条新上沿及两个公共端点 \((7/13,15/26),(15/26,7/13)\)。由此，平衡截断指数的无条件可逼近上确界由 \(6/11\) 推进至 \(5/9\)，相应的互补阈值下确界由 \(5/11\) 推进至 \(4/9\)。

外层 Poisson 与 Vinogradov–Korobov 零频主项同 Paper 3。对于全部平衡范围 \(0<\eta<5/9\)：当 \(0<\eta<1/18\) 时 \((5/9-\eta,5/9-\eta)\in\mathcal D_{\rm new}\) 直接适用上述三线性估计；当 \(\eta=1/18\)（即 \(a_0=b_0=1/2,\ c_*=0,\ r_{\rm opt}=1/6\)）时，旧谱角点 \(L_1=-25/512,\ L_2=-1/16\) 与初等行 \(I_0=-1/2,\ I_1=F_{\rm diag}=-1/12,\ F_0=-1/3\) 均保留严格负余量；当 \(1/18<\eta<5/9\) 时，对每个保留块有 \(AB/P_*\le N^{1/9-2\eta}\)，为 \(N\) 的负幂，故所有非零频率直接由外层 Poisson 变换的 Schwartz 衰减压至 \(O_A(N^{-A})\)。合并零频主项后，对所有正整数 \(N\)（含素数阶乘与任意素数幂重数一致）均有
\[
\mathcal R_{Y,Z}(N)= N\widehat f_0(0)\mathfrak S(N)+ O_{f_0,a_0,b_0}\!\left(N e^{-c_0\Psi(N)}\right),
\]
且在平衡端点附近（\(0<\eta\le1/99\)）非零频误差满足
\[
\mathcal R_{Y,Z}^{\,h\ne0}(N) \ll_{f_0,\eta,\varepsilon}N^{1-9\eta/8+\varepsilon}.
\]
