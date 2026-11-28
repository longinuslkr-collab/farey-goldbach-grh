# Dirichlet GRH 下伸展指数粗糙镜像素数–Möbius/Liouville 消去与固定幂次 Dickman 负偏定理

所有对数均为自然对数。记 $R_y(n)=\mathbf 1_{P^-(n)>y}$，约定 $P^-(1)=\infty$，$\pi(x)=\#\{p\le x\}$，并取
$$
\|w\|_{\rm BV}=\sup_{x\in[0,1]}|w(x)|+\operatorname{Var}_{[0,1]}(w).
$$
对 $N\ge3$，写 $L=\log N$，定义
$$
S_f(N,y;w)=\sum_{1\le a<N}\Lambda(a)f(N-a)R_y(N-a)w(a/N),
\qquad
P_f(N,y)=\sum_{p<N}f(N-p)R_y(N-p).
$$

**定理 1（Dirichlet GRH）。** 固定 $0<\alpha_0<1/2$、$0<\varepsilon<1/2-\alpha_0$，令 $y=\exp(L^{\alpha_0})$。对全体整数 $N\ge3$、$w\in BV([0,1];\mathbb C)$ 和 $f\in\{\mu,\lambda\}$，
$$
\begin{aligned}
|S_f(N,y;w)|&\ll_{\alpha_0,\varepsilon}
\|w\|_{\rm BV}\frac{N}{\log y}L^{-(1/2-\alpha_0)+\varepsilon},\\
|P_f(N,y)|&\ll_{\alpha_0,\varepsilon}
\frac{\pi(N)}{\log y}L^{-(1/2-\alpha_0)+\varepsilon}.
\end{aligned}
\tag{T1}
$$

**定理 2（Dirichlet GRH）。** 对任意固定 $\varepsilon>0$，全体 $N\ge3$ 和上述 $w$ 一致满足
$$
|S_\lambda(N,1;w)|\ll_\varepsilon\|w\|_{\rm BV}N L^{-1/2+\varepsilon},
\qquad
|P_\lambda(N,1)|\ll_\varepsilon\pi(N)L^{-1/2+\varepsilon}.
\tag{T2}
$$

**定理 3（无条件）。** 固定 $0<\delta<1$，记 $\rho_{\rm D}$ 为 Dickman 函数。对 $f\in\{\mu,\lambda\}$，
$$
\sum_{X<N\le2X}P_f(N,N^\delta)
=-\left(\frac32+o_\delta(1)\right)\rho_{\rm D}(1/\delta-1)
  \frac{X^2}{(\log X)^2}.
\tag{T3}
$$
特别地，对任一 $f$，全体偶数 $N$ 上一致的 $P_f(N,N^\delta)=o(\pi(N)/\log(N^\delta))$ 不成立。

## 1. 解析输入、参数与约化

定理 1、2 采用以下本地输入。文中“Dirichlet GRH”包括模 $1$ 的 $\zeta$ 函数。

- **3A §§4.1–4.3。** 对任意固定 $K>0$、$q\le N^K$，(4.2) 给主特征素数定理及逐特征误差 $O_K(N^{3/4}L^{O(1)})$，而 §4.3 给任意 $b\bmod q$ 与任意整数区间 $\mathcal J\subseteq[1,N]$ 的 $\sum_{n\in\mathcal J,\ n\equiv b\bmod q}\mu(n)\ll_{\xi,K}N^{1/2+\xi}$。§§4.1–4.2 还给 Dirichlet $L$ 函数倒数界与截断 Perron 的统一估计。
- **3A §5.1、(5.2)、(6.11)。** §5.1 给带小素数 Euler 因子截断和多项式高度扭曲的粗 Möbius 和估计。(5.2)、(6.11) 分别估计直接方程的主弧平方型与小弧差。本文在 §4 检验盒、标签、单位性、粗系数及参数精度。
- **镜像稿 §§1–5。** 采用其单端模式、粗 Vaughan 恒等式和直接方程的 Perron 分离。下文具体证明额外粗筛、Liouville 系数和固定幂次筛界所需的推导。

[镜像稿](ReflectedPrimeMoebius_Proof.md) · [3A 稿](QuantitativeTarget3A_Proof.md)

统一处理两个辅助情形 $(f,y)=(\mu,\exp(L^{\alpha_0}))$ 及 $(f,y)=(\lambda,1)$。在第二个情形，把内部参数 $\alpha_0$ 取为 $0$，并可先把外部 $\varepsilon$ 限制在 $(0,1/2)$。较大的 $\varepsilon$ 由单调性得到。令
$$
e=\min(\varepsilon/4,1/10),\quad
\alpha=\alpha_0+e/4,\quad \jmath=e/4,\quad
\beta=\tfrac12-e,\quad\varrho=\tfrac12-e/2,\quad
\zeta=(1+\beta)/2,\quad z=\exp(L^\zeta).
$$
则 $0<\alpha<\beta<\zeta<1$，而
$$
\begin{aligned}
\gamma&:=\beta-\alpha=\tfrac12-\alpha_0-\tfrac54 e,\\
\eta&:=\gamma-(\tfrac12-\alpha_0-\varepsilon)=\varepsilon-\tfrac54 e\ge 11\varepsilon/16>0,\\
\varrho-(\beta+\jmath)&=e/4>0,\qquad
1-(\varrho+\beta+\jmath)=5e/4>0 .
\end{aligned}
\tag{1}
$$
固定 $S\ge3$。盒内系数的对数幂指数可取 $C=2$，取平方型目标精度 $\mathscr E=2(S+10)$。依次取 $E_0=\mathscr E+4C+10$、$G_{\rm step}=E_0+5$、$A_0=\lceil G_{\rm step}+\beta+5\rceil$、$k=\lceil 2(G_{\rm step}+4)/\jmath\rceil$。3A 的历史参数为 $J_{\rm hist}=\lfloor L^\jmath\rfloor$、$H_{\rm hist}=\lceil L^\varrho/2\rceil$、$B=L^{A_0}$，并可取 $c_*=2k+3A_0+10$、$C_0=2(c_*+E_0+5)$。这些选择满足 $\jmath k/2>G_{\rm step}+3$、$A_0\ge G_{\rm step}+\beta+4$、$G_{\rm step}>E_0+3$ 与式 (1) 的两项历史预算。固定这些常数后，再选各截断精度。 [3A §7](<QuantitativeTarget3A_Proof.md:681>) · [镜像稿 §5](<ReflectedPrimeMoebius_Proof.md:323>)

以下先取充分大的 $N$，估计对任意整数子区间 $\mathcal I\subseteq[1,N-1]$ 一致。写 $V=N-a$。若 $\Lambda(a)>0$ 且 $(a,N)>1$，则 $a=p^j$ 且 $p\mid N$，其总 $\Lambda$ 权至多 $L\omega(N)\ll L^2$。删去 $a<N/L^2$ 或 $V<N/L^2$ 的部分花费 $O(N/L)$，这里使用 $\Lambda(a)\le L$。最后把 $\Lambda(a)$ 换为 $\Lambda_z(a)=\Lambda(a)R_z(a)$，误差至多 $L\pi(z)\le L\exp(L^\zeta)=O_A(NL^{-A})$，其中 $A>0$ 任意固定。这些删项对所有 $|f|\le1$ 成立。单位切片上 $(a,N)=(V,N)=1$。

## 2. 单端异常筛与素数阶乘

设 $b=\lfloor\gamma\log L/\log 2\rfloor$，并令
$$
\ell_j=2^{j-1}L^\alpha,\qquad
\mathcal P_j^0=\{p\text{ 素数}:e^{\ell_j}<p\le e^{2\ell_j},\ p\nmid N\},
\qquad 1\le j\le b.
$$
各区间互斥，最大 $\log p$ 不超过 $L^\beta$。所有模式素数都大于 $\exp(L^\alpha)>y$。大 $N$ 时 $b\ge3k$。令 $E(V)$ 表示命中不足 $3k$ 个区间，$T(V)=1-E(V)$。由镜像稿 (2.1)，对每个固定 $A>0$，
$$
\sum_{p\in\mathcal P_j^0}p^{-1}\asymp1,\qquad
\prod_{p\in\mathcal P_j^0}\left(1-\frac1{p-1}\right)
=\frac12+O_A(L^{-A}).
\tag{2}
$$
这里的统一性也可从 3A (4.2) 的模 $1$ 版本直接看出。以求和上限 $t$ 作为该式的大参数，去掉高次素数幂后得到 $\sum_{p\le t}\log p=t+O(t^{3/4}(\log t)^{O(1)})$。分部求和给 $\sum_{e^\ell<p\le e^{2\ell}}p^{-1}=\log 2+O_A(L^{-A})$ 在 $L^\alpha\le\ell\le L^\beta$ 上成立，因为误差为 $O(e^{-\ell/4}\ell^{O(1)})$。删去 $p\mid N$ 花费至多 $O(Le^{-L^\alpha})$，而 $\sum_{p>e^{L^\alpha}}p^{-2}\ll e^{-L^\alpha}$，故用 $1/(p-1)$ 代替 $1/p$ 并展开乘积对数都在相同误差内。 [镜像稿 §2.1](ReflectedPrimeMoebius_Proof.md)

在定理 1 的粗糙尺度上 $y>2$。若 $N$ 为奇数，则 $R_y(V)=1$ 强制 $V$ 为奇数，故 $\Lambda(a)\ne0$ 时只能有 $a=2^j$。权重总和为 $O(L)$，无权素数和至多一项。另一方面，$2\nmid N$ 使
$$
D_N(y):=\prod_{\substack{p\le y\\p\nmid N}}\left(1-\frac1{p-1}\right)=0.
$$
从此在粗糙情形只需处理偶数 $N$。当 $y=1$ 时允许任意奇偶性，且 $D_N(1)=1$。

在精确单位切片上，$p\mid N$ 不可能整除 $V$。因此强制粗糙度只需禁 $p\le y,\ p\nmid N$。每个异常 $V$ 可以把命中的区间扩充为恰有 $3k-1$ 个区间的豁免集 $\mathcal J$。对固定 $\mathcal J$ 取禁集
$$
\mathcal Q_{\mathcal J}
=\{p\le y:p\text{ 素},\ p\nmid N\}
\ \cup\ \bigcup_{j\notin\mathcal J}\mathcal P_j^0 .
$$
将单位切片上的非负和用全区间 $1\le a<N$ 上的 $\Lambda$ 加权禁事件上界覆盖。禁集的两部分互不相交。对任意选中的不同素数组成的乘积 $d$，CRT 将联合命中事件写成 $a\equiv N\bmod d$。因 $(d,N)=1$，进程素数定理给
$$
\sum_{\substack{1\le a<N\\a\equiv N\bmod d}}\Lambda(a)
=N\prod_{p\mid d}\frac1{p-1}+O\bigl(N^{3/4}L^{O(1)}\bigr).
\tag{3}
$$
这是联合主密度分解所需的精确独立性。

具体地，令 $r$ 为 $\asymp\log L$ 的偶数，$h$ 为命中的禁素数个数。截断 $\sum_{j=0}^r(-1)^j\binom hj$ 点态上界 $\mathbf 1_{h=0}$，相邻奇数阶给下界。把 (3) 的主项视作独立 Bernoulli 事件后，截断与精确乘积之差至多 $(\sum_{p\in\mathcal Q_{\mathcal J}}1/(p-1))^{r+1}/(r+1)!$。这里 $\sum_{p\in\mathcal Q_{\mathcal J}}1/(p-1)\ll\log L$，且 $\log p\le L^\beta$。取足够大的固定截断常数即可将这一尾部压至 $O_A(L^{-A})$。各乘积 $d$ 不同，数量至多 $\exp(O(L^\beta\log L))=N^{o(1)}$，故总进程误差为 $N^{3/4+o(1)}$。固定 $\mathcal J$ 的共同主密度于是恰为
$$
D_N(y)\prod_{j\notin\mathcal J}\prod_{p\in\mathcal P_j^0}\left(1-\frac1{p-1}\right)
=D_N(y)\,2^{-b+3k-1}(1+O(bL^{-2})).
\tag{4}
$$
对 $\mathcal J$ 并集取上界，使用 $\Lambda\ge0$ 和 $\binom{b}{3k-1}\le b^{3k-1}$，得到单位切片上的异常质量界
$$
\sum_{\substack{1\le a<N\\(a,N)=1}}\Lambda(a)R_y(V)E(V)
\ll N D_N(y)2^{-b}(1+\log L)^{3k-1}+O_A(NL^{-A}).
\tag{5}
$$
各绝对误差先取高于 $A$ 的固定精度，用于承担豁免集数。$N^{3/4+o(1)}$ 也可如此吸收。

对偶数 $N$，
$$
D_N(y)
=\prod_{3\le p\le y}\left(1-\frac1{p-1}\right)
 \prod_{\substack{3\le p\le y\\p\mid N}}\frac{p-1}{p-2}
\asymp \frac1{\log y}\prod_{\substack{3\le p\le y\\p\mid N}}\frac{p-1}{p-2}.
\tag{6}
$$
式中 $1-1/(p-1)=(1-1/p)(1-1/(p-1)^2)$，所以 Mertens 乘积和后一绝对收敛的正乘积给出比较。对 $p\le L$，所有倒因子之积为 $O(\log L)$。对 $p>L,\ p\mid N$，至多有 $L/\log L$ 个素数，对数贡献为 $O(1/\log L)$。故 $D_N(y)\ll(\log L)/\log y$ 一致于偶数 $N$。这一损失确实可以达到该量级。取 $N=\prod_{p\le t}p$，则 $L=\sum_{p\le t}\log p\sim t$，且 $y>t$ 从某个阈值起成立，因而两个 Mertens 乘积常数相消，给 $D_N(y)\sim\log t/\log y\sim\log L/\log y$。

因为 $2^{-b}\le 2L^{-\gamma}$，在粗糙情形 (5) 的主项至多
$$
\ll \frac{N}{\log y}L^{-\gamma}(1+\log L)^{3k}.
\tag{7}
$$
令 $t=\log L\ge0$、$j=\lceil3k/2\rceil$。由 $1+t\le\sqrt{2(1+t^2)}$，剩余因子由 $2^{3k/2}(1+t^2)^j$ 控制。展开 $(1+t^2)^j$，而对 $i\ge1$ 有 $\sup_{t\ge0}t^{2i}e^{-\eta t}=(2i/(\mathrm e\eta))^{2i}$，常数项的上确界为 $1$。由 (1)，$\eta=\varepsilon-5e/4>0$ 正好吸收全部额外因子，给出 (T1) 的绝对尺度。对 $y=1$，在 (5) 直接使用 $D_N(1)=1$、$\alpha_0=0$，同样得到 $NL^{-1/2+\varepsilon}$。

## 3. 典型项的 Type I

对 $T(V)=1$，固定其最早命中的 $3k$ 个区间 $j_1<\cdots<j_{3k}$，所得模式指示记为 $\phi(V)$。它要求这 $3k$ 个区间命中，且早于 $j_{3k}$ 的其余区间未命中。模式不交，数目至多 $b^{3k}$。取第 $1,4,\ldots,3k-2$ 个命中区间为活跃区间 $\mathcal P_1,\ldots,\mathcal P_k$，其对数左端 $\lambda_i^{\rm box}$ 满足 $\lambda_{i+1}^{\rm box}\ge8\lambda_i^{\rm box}$。写 $\phi=\phi^+\phi^-$，其中 $\phi^+$ 仅要求活跃区间命中，$\phi^-$ 只依赖于非活跃素数。

令 $u=v=N^{1/50}$、$\nu=\mu R_z$、$\ell_z(n)=R_z(n)\log n$。用 Dirichlet 卷积和 $R_z$ 的完全乘法性，
$$
\nu*R_z=\delta_1,\qquad
\Lambda_z*R_z=\ell_z,\qquad
\Lambda_z=(\Lambda_z)_{\le v}+\nu_{\le u}*\ell_z
 -(\nu_{\le u}*(\Lambda_z)_{\le v})*R_z
 +\nu_{>u}*((\Lambda_z)_{>v}*R_z).
\tag{8}
$$
第一项在裁后区间上为零。中间两项是 Type I，末项留到 §4。对固定模式和裁后子区间，Type I 形如
$$
\sum_{\substack{dh\in\mathcal I\\(d,N)=(h,N)=1}}
A(d)R_z(h)g(h)f(N-dh)\phi(N-dh)R_y(N-dh).
\tag{9}
$$
第一项 $d\le u,\ |A(d)|\le1,\ g(h)=\log h$。第二项 $d\le uv=:H_*=N^{1/25}$、$g(h)=1$、$|A(d)|\le\sum_{r\mid d}\Lambda(r)\le L$。以下统一用 $|g|\le L$、$\sum_{d\le H_*}|A(d)|/d\ll L^2$ 及 $\sum_{d\le H_*}|A(d)|\le H_*L$。

**操作顺序。** 首先在 (9) 的精确单位切片上把 $R_y(V)$ 改写为 $R_{\mathcal Q_y}(V)=\prod_{p\in\mathcal Q_y}\mathbf 1_{p\nmid V}$，其中 $\mathcal Q_y=\{p\le y:p\text{ 素},\ p\nmid N\}$。然后在真实支撑 $R_z(h)=1$ 上删除 $(h,N)=1$，保留 $(d,N)=1$。新增的 $h$ 必被某个 $p>z,\ p\mid N$ 整除，故这步的绝对误差
$$
\ll L\sum_{\substack{p\mid N\\p>z}}\sum_{d\le H_*}|A(d)|\bigl(N/(dp)+1\bigr)
\ll (N/z+H_*)L^{O(1)}.
\tag{10}
$$
最后才展开筛。删除单位条件之后，仍保留此前写好的 $\mathcal Q_y$，所以新筛项所用的每个 $V$-侧素数都与 $N$ 互素。

对任意有限素数集 $\mathcal P$，记 $R_{\mathcal P}(n)=\prod_{p\in\mathcal P}\mathbf1_{p\nmid n}$。取 $H_{\rm I}=\lceil c_{\rm I}\log L\rceil$。Bonferroni 交错二项式恒等式给
$$
\left|R_{\mathcal P}(n)-
\sum_{\substack{d\mid n,\ d\ \rm squarefree\\ p\mid d\Rightarrow p\in\mathcal P,\ \omega(d)\le H_{\rm I}}}\mu(d)\right|
\le
\sum_{\substack{d\mid n,\ d\ \rm squarefree\\ p\mid d\Rightarrow p\in\mathcal P,\ \omega(d)=H_{\rm I}+1}}1 .
\tag{11}
$$
若 $\mathcal P\subseteq\{p:p\le z\}$，恰含 $H_{\rm I}+1$ 个素数的除数倒数和至多 $(\sum_{p\le z}p^{-1})^{H_{\rm I}+1}/(H_{\rm I}+1)!$。由于 $\sum_{p\le z}p^{-1}\ll\log L$，按指定精度选 $c_{\rm I}$ 后即为 $O_A(L^{-A})$。保留和边界除数均不超过 $Z_{\rm I}=z^{H_{\rm I}+1}=N^{o(1)}$。

第一层先截断 $R_z(h)$，保留真实的 $R_{\mathcal Q_y}(V)\phi(V)$。边界除数 $d_0\mid h$ 的计数至多 $N/(dd_0)+1$，故由其倒数和及至多 $Z_{\rm I}$ 个舍入误差得到 $O_A(NL^{-A})$。第二层把 $\phi(V)$ 的每个命中条件写成 $1-$相应未命中条件，展开为至多 $2^{3k}$ 个符号项，再将各项的未命中集合与 $\mathcal Q_y$ 合并。在第一层保留的 $d_0$ 下，若 $d_V\mid V$ 有解，则
$$
(dd_0,d_V)=1.
\tag{12}
$$
确因任一共同素因子会同时整除 $dh$ 与 $V=N-dh$，继而整除 $N$，与 $d_V$ 的全部素因子避开 $N$ 矛盾。故 $h=d_0t$ 时，$t$ 在模 $d_V$ 下落入唯一剩余类，相应计数至多 $N/(dd_0d_V)+1$。第二层尾项由 $d_V$ 边界倒数和、$\sum_{d_0}d_0^{-1}\le\prod_{p\le z}(1+1/p)\ll L^{O(1)}$ 和总舍入成本 $O(L^2H_*Z_{\rm I}^2)$ 控制，也为 $O_A(NL^{-A})$。选 $c_{\rm I}$ 时预先计入上述固定对数幂。

保留的 $(d,d_0,d_V)$ 将 $V\equiv N\bmod dd_0,\ V\equiv0\bmod d_V$ 合并为模 $dd_0d_V\le H_*Z_{\rm I}^2$ 的单模约束。$g(h)=\log h$ 的情形以 Abel 求和支付 $O(L)$，因为 $g((N-V)/d)$ 单调，且 $0\le g\le L$。对 $f=\mu$ 用 3A §4.3 的全剩余类估计，遍历至多 $H_*Z_{\rm I}^2$ 个三元组，给每模式
$$
O_\xi(N^{1/2+1/25+\xi+o(1)})+O_A(NL^{-A}).
\tag{13}
$$
取 $\xi=1/10$ 得指数 $16/25+o(1)<1$。乘过模式数 $b^{3k}\le L$（充分大 $N$），(13) 给 $O_S(NL^{-S})$。

**无粗糙限制的 Liouville 单模估计。** 对任意模 $q$ 的 Dirichlet 特征，在 $\Re s>1$ 用绝对收敛的 Euler 乘积得到
$$
\sum_{n=1}^\infty\lambda(n)\chi(n)n^{-s}
=\prod_p(1+\chi(p)p^{-s})^{-1}
=L(2s,\chi^2)/L(s,\chi).
\tag{14}
$$
此式亦由 $\lambda(n)=\sum_{d^2\mid n}\mu(n/d^2)$ 推出。取固定 $\eta'>0$，在 $\Re s\ge1/2+\eta'$ 上分子绝对收敛且至多 $\zeta(1+2\eta')$。3A §4.1 给任意固定 $K,A,\sigma_0>0$ 下统一的 $L(s,\chi)^{-1}\ll_{\eta',K,A,\sigma_0}N^{\sigma_0}$，其中 $q\le N^K,\ |\Im s|\le N^A,\ \Re s\ge1/2+\eta'$。取半整数端点，用 3A (4.1) 选择高度 $N^4$ 或更高固定幂。移线至 $1/2+\eta'$，竖线给 $O(N^{1/2+\eta'+\sigma_0}L)$，水平线和截断误差是更小的幂次误差。此处 $L(2s,\chi^2)$ 的潜在极点在 $s=1/2$，主特征 $L(s,\chi)^{-1}$ 在 $s=1$ 处全纯且为零，GRH 排除了带内其他极点。取 $\eta',\sigma_0$ 足够小即可得 $O_\xi(N^{1/2+\xi})$。

对一般剩余类 $b\bmod m$，取 $g=(b,m)$，其中 $b=0$ 时 $g=m$。写 $V=gu$，则 $u\equiv b/g\bmod m/g$ 为单位类，模 $1$ 按平凡单位群处理。完全乘法性给 $\lambda(V)=\lambda(g)\lambda(u)$，变量 $u$ 无额外互素条件。用单位类的特征正交，再应用 (14) 的部分和估计，得到同一精度。因此 (13) 也适用于 $f=\lambda,y=1$。 [3A §§4.1–4.3](QuantitativeTarget3A_Proof.md)

## 4. 典型项的 Type II

式 (8) 的末项在单位切片上的两个系数为
$$
\alpha_m=\mu(m)R_z(m)\mathbf1_{m>u}\mathbf1_{(m,N)=1},\qquad
\beta_n=R_z(n)\mathbf1_{(n,N)=1}\sum_{\substack{r\mid n\\r>v}}\Lambda(r).
\tag{15}
$$
第二系数在 $n\le v$ 处为零，按 $n<N$ 截断后满足 $0\le\beta_n\le L$。倍增盒数 $O(L^2)$。记一个盒的边尺度为 $M,B_0$，并写 $X_{\rm box}=MB_0$，则 $M,B_0\ge N^{1/50}>N^{1/200}$、$N/(4L^2)\le X_{\rm box}\le N$。镜像稿 (4.5) 的半整数 Perron 分离把区间条件 $mn\in\mathcal I$ 拆为两个系数上的乘积权，积分总绝对质量 $O(L)$，相位高度至多 $N^4$。逐点截断误差 $O(N^{-3})$，每盒总代价 $O(X_{\rm box}LN^{-3})$，对当前 $|f\phi R_y|\le1$ 的被乘项一致。分离后仍保留 $N-mn>0$。

固定一个典型模式。标签 $a_{\rm lab}$ 由每个活跃区间各取一个素数相乘，$\mathcal A$ 为其集合。写 $\omega_i(q)$ 为 $q$ 的不同活跃区间 $\mathcal P_i$ 素因子数。先删去 $p^2\mid V$ 的点，其中 $p$ 遍历活跃素数。对每个 $m$，因 $R_z(m)=1$ 而 $(m,p)=1$，条件 $p^2\mid N-mn$ 使 $n$ 落入唯一模 $p^2$ 类。由于 $p^2\le\exp(2L^\beta)\ll B_0$，这种点在盒内有 $O(X_{\rm box}/p^2)$ 个，故总代价 $\ll X_{\rm box}L^{2C}e^{-L^\alpha}$。在其余点上，对每个 $a_{\rm lab}\mid V$，
$$
f(V)=(-1)^k f(V/a_{\rm lab}),\quad
\phi^-(V)=\phi^-(V/a_{\rm lab}),\quad
R_y(V)=R_y(V/a_{\rm lab}).
\tag{16}
$$
第一式对 $\mu$ 由互素乘法性成立，对 $\lambda$ 由完全乘法性成立。第二式来自非活跃素数判定，第三式因为活跃素数都大于 $\exp(L^\alpha)>y$，所以 $a_{\rm lab}$ 无 $p\le y$ 的素因子。

将 $q_0=V/a_{\rm lab}$ 并定义
$$
c_{f,y}(q_0)=
\frac{f(q_0)\phi^-(q_0)R_y(q_0)}
     {\prod_{i=1}^k(1+\omega_i(q_0))}\quad(q_0\ge1).
\tag{17}
$$
若某区间漏命中，标签和与 $f(V)\phi(V)R_y(V)$ 皆为零。若命中全部活跃区间，且各活跃素数在 $V$ 中至多出现一次，则 (17) 的分母恰为可选标签数 $\prod_i\omega_i(V)$，从而
$$
f(V)\phi(V)R_y(V)=(-1)^k\sum_{\substack{a_{\rm lab}\in\mathcal A\\a_{\rm lab}\mid V}}c_{f,y}(V/a_{\rm lab}).
\tag{18}
$$
把删去的点放回右端时，因 $1+\omega_i(V/a_{\rm lab})\ge\omega_i(V)$，标签和的绝对值仍至多 $1$。这一步也只支付原删项量级。

用 3A §3 的光滑标签倍增分割 $\eta_Y$，支撑 $Y\le a_{\rm lab}\le4Y$，尺度数 $O(L)$，且 $L^\alpha\ll\log Y\ll_k L^\beta$。对固定盒、相位与尺度，记 $\mathcal V=\prod_i\sum_{p\in\mathcal P_i}p^{-1}\asymp_k1$，并写
$$
\begin{split}
S_Y(q_0)&=\sum_{mn+a_{\rm lab}q_0=N}
 \eta_Y(a_{\rm lab})\widetilde\alpha_m\widetilde\beta_n,\qquad
\mathcal R_Y=\mathcal V^{-2}\sum_{q_0\in\mathbb Z}|S_Y(q_0)|^2,\\
\left|\sum_{q_0>0}c_{f,y}(q_0)S_Y(q_0)\right|
&\le (N/Y)^{1/2}\mathcal V\,\mathcal R_Y^{1/2}.
\end{split}
\tag{19}
$$
此处 $|c_{f,y}|\le1$，而 $q_0>0$ 且 $q_0<N/Y$。波浪号包含 Perron 权。粗糙限制和反射侧的 $f$ 已随 $c_{f,y}$ 在进入平方型前消去。

平方型的两对解给 $b_{\rm lab}mn-a_{\rm lab}rs=N(b_{\rm lab}-a_{\rm lab})$，恰是 3A 的直接方程。互素标签下这条行列式约束反推共同整数余因子，共素因子标签对由 3A §6 的误差计算处理。由 (15)，两边系数支撑于模 $N$ 的单位，第一系数 $z$-粗，且实际系数大小不超过 $L^C$。活跃素数避开 $N$，并全大于 $B=L^{A_0}$。相邻活跃对数端点之比至少为 $8$，符合 §6 的历史测试，包括全返回步。第一系数的 $z$-粗支撑也保证物理端点的唯一标签归约。主弧的非例外特征使用 3A (4.2) 的标签素数估计，及 $\sum_{n\le4X_{\rm box}}\tau(n)^2\ll X_{\rm box}L^3$ 产生的 (5.1) 型二次矩。例外特征使用 3A §5.1 的粗 Möbius 移线，其竖线节省因子为 $\exp(-cL^{1-\zeta})$，多项式高度的 Perron 扭曲、模数至多 $NB^2$ 及盒内有界变差权均在输入范围内。这里移线始终作用于 (15) 的 $\mu(m)R_z(m)$，即使反射侧取 $\lambda$ 也一样。

因此 3A (5.2) 与 (6.11) 原样给 $\mathcal R_Y\ll_{\mathscr E}X_{\rm box}YL^{-\mathscr E}$。由 (19)，每块为 $O(\sqrt{NX_{\rm box}}L^{-\mathscr E/2})$。盒、尺度、模式和 Perron 积分的总成本为 $O(L^5)$，加回平方删项及截断误差后得到 $O_S(NL^{-S})$，且对 $\mathcal I$ 一致。取 $S>\alpha_0+1/2$ 时该误差严格小于 $(N/\log y)L^{-1/2}$ 在粗糙尺度上的量级。 [镜像稿 §4](ReflectedPrimeMoebius_Proof.md) · [3A §§5–7](QuantitativeTarget3A_Proof.md)

## 5. 组装、BV 权、去对数权和粗 Liouville

异常部分由 (5)–(7) 控制，典型部分由 Type I 和 Type II 控制。加回 §1 删项，因 $L\ge1$、$\alpha_0+1/2<1$，在两个辅助情形均得到
$$
\sup_{\substack{\mathcal I\subseteq[1,N-1]\\\mathcal I\text{ 为整数区间}}}
\left|\sum_{a\in\mathcal I}\Lambda(a)f(N-a)R_y(N-a)\right|
\ll_{\alpha_0,\varepsilon} NL^{-1/2+\varepsilon}.
\tag{20}
$$
在伸展指数尺度下，(20) 的右端恰等于 $(N/\log y)L^{-(1/2-\alpha_0)+\varepsilon}$。在 $y=1$ 情形，内部 $\alpha_0=0$，故常数只依赖 $\varepsilon$。

在 $R_y(V)=1$ 上，若 $\mu(V)\ne\lambda(V)$，则 $V$ 含某个素数平方 $\ell^2\mid V$，且 $\ell>y$。事实上，平方自由时两函数都等于 $(-1)^{\omega(V)}$，而在其余点上 $|\mu(V)-\lambda(V)|=1$。在伸展指数尺度上，任何整数子区间的差额因此至多
$$
L\sum_{\substack{y<\ell\le\sqrt N\\ \ell\ {\rm prime}}}(N/\ell^2+1)
\ll L(N/y+\sqrt N)=O_{\alpha_0,A}(NL^{-A})
\tag{21}
$$
对任意固定 $A>0$ 成立。对有界权再乘 $\|w\|_\infty$ 即可。这一步把 (20) 的粗 Möbius 结论传给粗 Liouville。无粗糙限制的 Liouville 已由 (14)、(17) 分别在 Type I 和 Type II 中处理。

令 $A_m=\sum_{a=1}^m\Lambda(a)f(N-a)R_y(N-a)$、$w_a=w(a/N)$。离散 Abel 恒等式给
$$
\sum_{a=1}^{N-1}\Lambda(a)f(N-a)R_y(N-a)w_a
=A_{N-1}w_{N-1}+\sum_{a=1}^{N-2}A_a(w_a-w_{a+1}).
\tag{22}
$$
点态变差定义直接给出右端 $\le \|w\|_{\rm BV}\sup_m|A_m|$ 的模长上界，对复值权和跳跃点的实际取值均成立。

对 $w=1$，高次素数幂的总 $\Lambda$ 权为 $O(\sqrt N L^2)$。逐素数写 $\log(N/p)=\int_p^Ndt/t$ 并交换有限和与积分，得
$\sum_{p<N}\log(N/p)=\int_2^N\pi(t)\,dt/t\ll N/L+\sqrt N\ll N/L$，其中分界 $\sqrt N$ 以下用 $\pi(t)\le t$，以上用 $\pi(t)\ll t/\log t$。由于 $|fR_y|\le1$，
$$
|S_f(N,y;1)-L P_f(N,y)|\ll \sqrt N L^2+N/L.
\tag{23}
$$
除以 $L$，再用 $\pi(N)\asymp N/L$，得到 (T1)、(T2) 的无权形式。所有“大 $N$”阈值仅取决于已固定参数。对剩余有限的 $N\ge3$，使用 $|S_f|\le NL\|w\|_\infty$、$|P_f|\le\pi(N)$ 扩大常数。这里每个目标正尺度对 $N\ge3$ 均非零。

## 6. 固定幂次的无条件负平均

固定 $0<\delta<1$，令 $Y=X^\delta$、$L_X=\log X$、$M_\mu(t,Y)=\sum_{n\le t}\mu(n)R_Y(n)$。记 $\rho_{\rm D}(u)=1$（$0\le u\le1$），并在 $u>1$ 满足 $u\rho_{\rm D}'(u)=-\rho_{\rm D}(u-1)$。由此 $u\rho_{\rm D}(u)=\int_{u-1}^u\rho_{\rm D}(s)\,ds$ 对 $u\ge1$ 成立，排除任何有限的首个零点，所以 $\rho_{\rm D}(u)>0$ 对有限 $u\ge0$ 成立。

由 Lachand–Tenenbaum 的公式 (1.4)，在 $\exp((\log t)^{2/5+\kappa})\le Y\le t/2$ 下有
$$
M_\mu(t,Y)=
\frac{t\,\rho_{\rm D}'(u)}{\log Y}
+O\left(\frac{t|\rho_{\rm D}'(u)|\log(u+1)}{(\log Y)^2}
         +\frac{Y}{\log Y}\right),\qquad u=\frac{\log t}{\log Y}.
\tag{24}
$$
取固定 $0<\kappa<3/5$，则 $X\le t\le2X$ 时两项范围条件从某个 $X_\delta$ 起一致成立。此时 $u\to1/\delta>1$ 一致，$Y/\log Y=o_\delta(X/L_X)$，并且 $\rho_{\rm D}'$ 在 $u>1$ 连续。因此
$$
M_\mu(t,Y)=
-\bigl(\rho_{\rm D}(1/\delta-1)+o_\delta(1)\bigr)\frac{t}{L_X}
\qquad(X\le t\le2X).
\tag{25}
$$
这里 $1/(\delta u)\to1$，因此 (25) 的常数中没有额外的 $\delta$ 因子。 [A. Lachand 与 G. Tenenbaum，Quart. J. Math. 66 (2015)，定理 1.1 与公式 (1.4)，作者修订版](https://tenenb.perso.math.cnrs.fr/PPP/note-som-crib.pdf#page=2)

以下用到一个一致的粗数计数。记 $B(t;Y)=\sum_{n\le t}R_Y(n)$。在 $t\le2X$ 时，任何 $n>1$ 的粗数至多有 $K_\delta=\lceil2/\delta\rceil$ 个素因子（含重数，$X$ 足够大）。固定除一个最大素因子外的有序素因子积 $Q$，剩余素因子至多有 $\pi(t/Q)\ll t/(Q\log Y)$ 种，若 $t/Q<Y$ 则零种。因 $\sum_{Y<p\le2X}1/p=O_\delta(1)$，遍历这些有序积只产生固定常数，故
$$
B(t;Y)\ll_\delta 1+t/L_X\qquad(0\le t\le2X).
\tag{26}
$$

先固定筛界 $Y$。令 $\pi(s)=0$ 当 $s<2$，则精确地
$$
\sum_{X<N\le2X}P_\mu(N,Y)
=\sum_{v\le2X}\mu(v)R_Y(v)\bigl(\pi(2X-v)-\pi(X-v)\bigr).
\tag{27}
$$
素数定理给 $\pi(s)=s_+/L_X+o(X/L_X)$ 在 $-2X\le s\le2X$ 上一致成立，其中 $s_+=\max(s,0)$。比如先在 $\eta X\le s\le2X$ 用素数定理及 $\log s=L_X+O_\eta(1)$，再对 $0\le s<\eta X$ 用单调性，最后令 $\eta\downarrow0$。由 (26)，在 (27) 中代入这一估计的绝对误差为 $o_\delta(X^2/L_X^2)$。又
$$
(2X-v)_+-(X-v)_+=\int_X^{2X}\mathbf1_{v\le t}\,dt,
$$
所以 (27) 等于 $L_X^{-1}\int_X^{2X}M_\mu(t,Y)\,dt+o_\delta(X^2/L_X^2)$。将 (25) 代入，利用 $\int_X^{2X}t\,dt=3X^2/2$，得到定理 3 的主项在固定筛界下成立。

**换回移动筛界。** 若 $Y$-粗的 $v\le2X$ 在某个 $X<N\le2X$ 处未通过 $N^\delta$-粗筛，则有素数 $\ell\in(Y,2^\delta Y]$ 整除 $v$。写 $v=\ell m$，则 $m$ 仍为 $Y$-粗。按 (26) 并用 $\pi(2^\delta Y)\ll_\delta Y/L_X$、$\sum_{Y<\ell\le2^\delta Y}\ell^{-1}\le\pi(2^\delta Y)/Y\ll_\delta1/L_X$，全部可能受影响的 $v$ 的个数至多
$$
\sum_{Y<\ell\le2^\delta Y}B(2X/\ell;Y)
\ll_\delta Y/L_X+X/L_X^2 .
\tag{28}
$$
对每个这样的 $v$，至多有 $\pi(2X)\ll X/L_X$ 个素数可与它配对。因此整个换界的绝对误差为 $O_\delta(XY/L_X^2+X^2/L_X^3)=o_\delta(X^2/L_X^2)$。这里使用了对 $m$ 的粗数计数，直接用所有倍数给出的界会少一个必要的对数节省。

**转到 Liouville。** 在移动筛界下，符号差支撑于 $v\le2X$ 含某个 $\ell>Y$ 的平方。这样的 $v$ 至多 $\sum_{\ell>Y}\lfloor 2X/\ell^2\rfloor\ll X/Y$ 个。乘上每个 $v$ 的 $O(X/L_X)$ 个配对，误差为 $O(X^2/(YL_X))=o_\delta(X^2/L_X^2)$。这证明 (T3) 同时适用于 $\mu,\lambda$。

**偶数一致消去被排除。** 充分大的 $X$ 确保 $Y>2$。奇数 $N$ 的和至多含 $p=2$ 一项，因此这些 $N$ 在 (T3) 中的总量是 $O(X)$。若偶数 $N$ 一致满足 $|P_f(N,N^\delta)|=o(\pi(N)/\log(N^\delta))$，则区间中全部偶数项的绝对值之和为 $o_\delta(X^2/L_X^2)$，与 (T3) 的严格负主项矛盾。事实上每个充分大的倍增区间都含某个偶数 $N$ 满足 $P_f(N,N^\delta)\le -c_\delta N/(\log N)^2$。当 $1/2\le\delta<1$ 时，筛后 $v<N$ 只可能为 $1$ 或素数，无权和即为一个至多 $1$ 的边界项减去第二素数大于 $N^\delta$ 的哥德巴赫表示数。

## 7. 伸展指数端点的历史矩预算

取 $y=\exp(L^\theta)$，其中 $1/2\le\theta<1$。仅估计无符号粗筛仍可沿用 §2 的 Bonferroni 步骤，此时取最高禁素数对数为 $L^\theta$。模数与项数至多 $\exp(O(L^\theta\log L))=N^{o(1)}$，故非负 $\Lambda$ 质量为 $O(NL^{-\theta}\log L)$。在此尺度要求符号相消，才需处理更大的活跃素数。

在 3A 的历史矩方法中，谱插值的可达点损失为 $(H_{\rm hist}DY)^{1/(2H_{\rm hist})}$。即使允许一个固定对数幂损失，也要 $H_{\rm hist}\gtrsim\log Y/\log L$。另一方面，(6.5) 逐路径、逐 CRT 类和逐网格盒使用 (6.3)，现行预算要求 $H_{\rm hist}\log Y=o(L)$，有 $J_{\rm hist}$ 时实际预算还更紧。固定幂次参数组装用 $\beta+\jmath<\varrho$、$\varrho+\beta+\jmath<1$，故 $\beta+\jmath<1/2$，排除了现有组装在 $\theta=1/2$ 以及更高固定指数上选取 $y$ 之上的活跃区间。

在 $\theta>1/2$ 时，即便把辅助标签开销暂时去掉，这两笔预算也因 $\log Y\gtrsim L^\theta$ 而冲突。端点 $\theta=1/2$ 上，放宽后的两条必要式本身尚容许形式上的对数余量，固定的返回步节省和完整路径预算仍待新的估计。随路径去重可把出现素数的计数从 $O_k(H_{\rm hist}(J_{\rm hist}+1))$ 降到 $O_k(H_{\rm hist}+J_{\rm hist})$，仍需为沿途新素数与相对位置付费。改小 $J_{\rm hist}$ 也会削弱返回步的 $(J_{\rm hist}+1)^{-k}$ 节省。跨越该固定指数需要新的整批带权根点平均或更强的谱转移估计。定理 3 的反例适用于固定 $\delta$。在伸展指数档 $u=\log N/\log y\to\infty$，因此 (25) 所用的固定正 Dickman 常数属于另一种极限。 [3A (6.3)、(6.5)、(6.9)–(6.11)](QuantitativeTarget3A_Proof.md)

## 8. 配套 Lean 证书的接口

[RoughPrimeParity.lean](../lean/FareyGoldbach/RoughPrimeParity.lean) 形式化核验以下步骤。

- `stretched_parameter_budget` 核对式 (1) 的参数预算，`loglog_power_absorption` 核对式 (7) 后的对数多项式吸收。
- `isRough_on_unit_slice` 与 `coprime_typeI_divisors` 核对 §3 的单位切片和式 (12)。`isRough_mul_label_iff` 核对式 (16) 的粗糙性等价。`moebius_ne_liouville_iff_rough_prime_square` 核对式 (21) 的差异支撑。
- `rough_prefix_liouville_sub_moebius` 把粗 Liouville 前缀与粗 Möbius 前缀之差精确写成大素数平方支撑上的修正和。`rough_liouville_prefix_estimates_of_moebius` 用式 (21) 对该修正和的估计，将 Möbius 的前缀输入转给 Liouville。
- `conditional_stretched_bounds` 与 `conditional_unrestricted_liouville_bounds_all_epsilon` 通过 `PrefixEstimates` 接收显式解析估计，并组装定理 1、2 的 BV 和无权素数界。所需解析估计见本文 §§1–5。
- `reflectedBlock_sum_swap` 核对式 (27) 型的有限交换求和。`no_uniform_even_smallness_of_negative_average` 以显式负平均假设推出偶数一致小量的矛盾。给出该负平均的解析渐近见 §6，使用 (24) 和素数定理。

在指定的 Lean 4.36.0 项目目录下，可用 `lake --log-level=error env lean -DwarningAsError=true <证书绝对路径>` 编译。证书中的 `#print axioms` 报告各核验结论的公理依赖。解析前缀界与 Dickman 极限分别以定理参数的方式进入对应的条件核验。
