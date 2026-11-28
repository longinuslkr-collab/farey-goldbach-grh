# 去 Kátai 的定量反射二元 Chowla 定理

**定理（Dirichlet GRH）。** 假设所有本原 Dirichlet $L$ 函数的非平凡零点都在 $\Re s=1/2$，包括 Riemann $\zeta$ 函数。对每个固定的 $w\in\mathrm{BV}([0,1];\mathbb C)$ 和 $0<\varepsilon<1$，存在只依赖于 $\varepsilon,w$ 的常数，使对每个整数 $N\ge3$ 都有

$$
C_N(w)=\sum_{1\le a<N}\mu(a)\mu(N-a)w(a/N)
\ll_{\varepsilon,w}N(\log N)^{-1+\varepsilon}.
$$

权的范数取 $\|w\|_\infty+\operatorname{Var}(w)$。未加下标的对数是自然对数，$(a,b)$ 表示最大公因数，$\tau_j$ 为有序 $j$ 因子计数。各个 $o(1)$ 都在固定 $\varepsilon$ 及随之选择的固定常数之后令 $N\to\infty$，并且对所有保留的切片、盒和标签均匀。

证明从本地 $\texttt{Target3A\_ReflectedChowlaAllIntegers.tex}$ 的历史算子框架出发。典型区间、行列式与历史法的思想归功于 Jared Duker Lichtman，以及 Guangshi Lü、Zhiwei Wang、Jie Wu。以下在 $U+V=Q$ 上直接配对。卷积分解、两个 GRH 估计、根点计数及历史估计均在文内推导。[Lichtman, *Improved bounds for the binary Chowla conjecture*, v1](https://arxiv.org/abs/2611.28392v1) · [Lü–Wang–Wu, *On the Hardy–Littlewood–Chowla conjecture*, v1](https://arxiv.org/abs/2610.20242v1)

配套 Lean 文件核验直接方程、异常恒等式、局部几何级数和参数预算，并把最终组装写成具有显式分析前提的蕴含。解析部分的论证在本稿中给出。

## §1 指数矩截断与两端裁切

置 $L=\log N$、$\theta=1/\log L$、$G_{\mathrm{gcd}}=\exp((\log L)^2)$。令 $a$ 在 $\mathbb Z/N\mathbb Z$ 上均匀分布。选用代表元 $0,\ldots,N-1$，约定 $(0,N)=N$。对 $p^\nu\parallel N$ 记 $J_p=\min(v_p(a),\nu)$，其中 $v_p(0)=\infty$。对 $0\le j\le\nu$，模 $p^\nu$ 恰有 $p^{\nu-j}$ 个剩余类被 $p^j$ 整除，故 $\Pr(J_p\ge j)=p^{-j}$。这包括 $j=\nu$ 时的零剩余类。由中国剩余定理，各 $J_p$ 独立，因此

$$
\begin{aligned}
\mathbb E[(a,N)^\theta]
 &=\prod_{p^\nu\parallel N}\mathbb E p^{\theta J_p},\\
\mathbb E p^{\theta J_p}
 &=1+\sum_{j=1}^{\nu}\bigl(p^{\theta j}-p^{\theta(j-1)}\bigr)p^{-j}
 =1+(1-p^{-\theta})\sum_{j=1}^{\nu}p^{-(1-\theta)j}.
\end{aligned}
$$

第二行把 $p^{\theta J_p}$ 写成相邻幂的望远镜和。对 $L\ge e^2$，有 $0<\theta\le1/2$。将几何和延伸至无穷，其值为 $p^{-(1-\theta)}/(1-p^{-(1-\theta)})$，分母至少 $1-2^{-1/2}$。局部因子的上界与 $\nu$ 无关。由 $\log(1+x)\le x$ 及 $1-p^{-\theta}\le\min(1,\theta\log p)$，其乘积的对数至多常数倍的

$$
\theta\sum_{p\le L^2} \frac{p^\theta\log p}{p}
 +\sum_{\substack{p\mid N\\p>L^2}}p^{-1+\theta}
 \ll \theta\log L+ \omega(N)e^2 L^{-2}\ll 1.
$$

这里 $(L^2)^\theta=e^2$ 且 $\omega(N)\le L/\log 2$。为见 $\sum_{p\le x}(\log p)/p\ll\log(2x)$，先用 $m<p\le 2m$ 的素数乘积整除 $\binom{2m}{m}\le 4^m$，沿二进区间求和得到 $\sum_{p\le x}\log p\ll x$，再分部求和。相同论证也给 $\sum_{p\le x}p^{-1}\ll1+\log\log(3x)$，对素数和 $\sum\log p$ 应用权 $1/(t\log t)$ 即可。剩余的 $3\le N<\exp(e^2)$ 是有限集，且每个对应的 $\theta$ 有定义，故可在绝对常数内纳入。由 Markov 不等式，

$$
\Pr((a,N)>G_{\mathrm{gcd}})\le G_{\mathrm{gcd}}^{-\theta}\mathbb E[(a,N)^\theta]\ll L^{-1}.
$$

因为 $|\mu|\le1$，在相关和中删除这些项的代价为 $O(\|w\|_\infty N L^{-1})$。满足 $1\le a<N/L^2$ 或 $1\le N-a<N/L^2$ 的项各至多 $N/L^2$ 个，故再付 $O(\|w\|_\infty NL^{-2})$。留下的整数同时满足两端不等式 $a,N-a\ge N/L^2$。

## §2 双端异常与双余类筛

全篇的 $\alpha,\beta,\jmath,\varrho,\zeta$ 在 §7 固定。设

$$
b_{\rm pat}=\left\lfloor\frac{(\beta-\alpha)\log L}{\log 2}\right\rfloor,
\qquad
\lambda_j^0=2^{j-1}L^\alpha,
\qquad
\mathcal P_j^0=\{p:e^{\lambda_j^0}<p\le e^{2\lambda_j^0},\ p\text{ 素},\ p\nmid N\}.
$$

令 $T(v)\in\{0,1\}$ 指示 $v$ 的素因子是否命中至少 $3k$ 个区间，令 $E(v)=1-T(v)$。恒等式

$$
1=T(V)+E(V)T(U)+E(V)E(U)
$$

直接来自 $T(U)+E(U)=1$。筛法先在未分片的变量 $a$ 上估计 $E(a)E(N-a)$。各素数区间的无命中密度为

$$
\prod_{p\in\mathcal P_j^0}(1-1/p)=\tfrac12+O_D(L^{-D})
\quad(D>0\text{ 固定}).
$$

具体地，§4.2 的 Dirichlet GRH Perron 论证在模 $1$ 处给 $\sum_{p\le x}\log p=x+O(x^{3/4}(\log(2x))^{O(1)})$。对权 $1/(t\log t)$ 部分求和，在 $(e^{\lambda},e^{2\lambda}]$ 的主项为 $\log 2$，误差为 $O((1+\lambda)^{O(1)}e^{-\lambda/4})$。去掉 $p\mid N$ 的倒数损失为 $O(Le^{-\lambda})$，二次及以上项用 $\sum_{p>e^{\lambda}}p^{-2}\ll e^{-\lambda}$。对 $\lambda\ge L^\alpha$，这些误差小于任意固定反对数幂。以下取 $N$ 充分大以使 $b_{\rm pat}\ge3k$，有限范围纳入 §7 的常数。

对每一端将所命中区间补足成恰有 $3k-1$ 个区间的豁免集 $J_1,J_2$。对固定一对豁免集，只用二者皆未豁免的区间，至少有 $b_{\rm pat}-2(3k-1)$ 个。令 $\mathcal P$ 为这些区间内的模式素数并集。在每个 $p\in\mathcal P$，两个禁余类 $0,N\pmod p$ 因 $p\nmid N$ 而不同。对无平方因子 $d$ 且 $p\mid d$ 均在 $\mathcal P$ 的情况，CRT 给出恰 $2^{\omega(d)}$ 条剩余类。在 $1\le a<N$ 命中这些素数禁类的总数为 $N2^{\omega(d)}/d+O(2^{\omega(d)})$。

取偶数 $r=2\lceil c\log L\rceil$。若一个整数命中 $h$ 个禁类素数，$\sum_{j=0}^r(-1)^j\binom hj$ 在 $h=0$ 时为 $1$，在 $1\le h\le r$ 时为 $0$，在 $h>r$ 时为 $\binom{h-1}{r}$。该式是全未命中的上界。将其求和后用上述 CRT 计数。与完整密度积的差至多 $S^{r+1}/(r+1)!$，其中 $S=\sum_{p\in\mathcal P}2/p\ll\log L$。这可对独立、成功概率各为 $2/p$ 的伯努利变量应用同一恒等式，因为对 $h>r$ 有 $\binom{h-1}{r}\le\binom{h}{r+1}$，然后展开 $\mathbb E\binom{h}{r+1}$。由 $r!\ge (r/e)^r$，取 $c$ 大可令密度误差为 $O_{A,k}(L^{-A-2})$。所有保留的 $d$ 均不超过 $\exp(r L^\beta)=N^{o(1)}$，每个 CRT 计数误差不超过 $2^r=L^{O(1)}$。这给总的舍入误差 $N^{o(1)}$。

对每个模式素数，$1-2/p\le(1-1/p)^2$ 由相减等于 $1/p^2$ 得出。因此每个双未豁免区间的密度贡献不超过 $(1/2+O_D(L^{-D}))^2$。乘过这些区间得到 $O_k(2^{-2 b_{\rm pat}})$，因为 $b_{\rm pat}\ll\log L$ 而删除的因子数至多 $6k-2$。豁免集对至多有 $\binom{b_{\rm pat}}{3k-1}^2\ll_k b_{\rm pat}^{6k-2}$ 个。将尾项及舍入误差乘此因子，得

$$
\#\{1\le a<N:E(a)E(N-a)=1\}
 \ll_{A,k} N 2^{-2 b_{\rm pat}}b_{\rm pat}^{6k-2}+N L^{-A}.
$$

此项在原和中只支付一次。固定 $g\mid N$ 后，所有模式素数均与 $g$ 互素，故 $T(gu)=T(u)$、$E(gu)=E(u)$。对交换项令新的 $U$ 为原来的 $V$、新的 $V$ 为原来的 $U$，于是该项采用权 $w(1-U/Q)$，模式在新的 $V$ 上，新的 $U$ 带有掩码 $E(U)$。反射保留权的无穷范数和总变差，且将整数区间变为整数区间。置 $z=\exp(L^\zeta)$，$\zeta>\beta$。所有模式素数均 $\le z$；若 $h$ 为 $z$-粗数，则 $E(qh)=E(q)$。在下节分解中，Type I 原支撑 $U=q_{\rm I}h$ 上将掩码一次性归入 $A(q_{\rm I})$，保留此处理后的系数再展开粗性筛。在 Type II 的原支撑 $U=mn$ 上 $m$ 为粗数，故将掩码归入第二系数 $\beta_n$。两次变更均用绝对值不超过 $1$ 的乘子，无须改变后续的系数界、尾项计数或第一系数中的解析权。

## §3 精确最大公因数切片与直接方程

固定 $g=(a,N)\le G_{\mathrm{gcd}}$，写 $N=gQ$、$a=gU$、$N-a=gV$。此映射给出 $U+V=Q$、$(U,Q)=1$，后者等价于 $(V,Q)=1$。反之这些条件连同 $U,V>0$ 唯一恢复该 $g$ 切片的 $a$。若 $g$ 含平方因子，切片每项为零。否则，由 Möbius 函数的定义及互素乘法性，

$$
\mu(gU)\mu(gV)
=\mu(U)\mu(V)\mathbf 1_{(UV,g)=1},
\qquad
\mathbf 1_{(UV,Q)=1}\mathbf 1_{(UV,g)=1}=\mathbf 1_{(UV,N)=1}.
$$

等价关系容许 $(g,Q)>1$。裁边后 $U,V\ge Q/L^2$，并且 $Q=N^{1-o(1)}$，因为 $\log g\le(\log L)^2=o(L)$。对 §2 中两个有典型端的项，均可把典型端记成 $V$。分部求和后，只须对每个整数子区间统一估计无权和。具体地，对子区间从 $A$ 到 $B$ 的系数序列 $c_u$，置 $C(t)=\sum_{A\le u\le t}c_u$，则

$$
\sum_{u=A}^{B} c_u w(u/Q)
=C(B)w(B/Q)+\sum_{u=A}^{B-1}C(u)\bigl(w(u/Q)-w((u+1)/Q)\bigr).
$$

故统一无权界乘 $\|w\|_\infty+\operatorname{Var}(w)$ 就控制原权或反射权。这里 $C(u)$ 的区间同时保留两端裁切及所有掩码。

对典型 $V$，把最早命中的 $3k$ 个区间记为一个模式。模式指示 $\phi(V)$ 要求这些区间命中而此前其余区间未命中，模式数至多 $\binom{b_{\rm pat}}{3k}=L^{o(1)}$（$k$ 固定）。把第 $1,4,7,\ldots,3k-2$ 个命中区间标为活跃，记为 $\mathcal P_i$，其对数左端点 $\lambda_i$ 满足

$$
L^\alpha\le\lambda_1,\qquad \lambda_k\le L^\beta,\qquad \lambda_{i+1}\ge 8\lambda_i.
$$

写 $\phi=\phi^+\phi^-$，$\phi^+$ 只要求这 $k$ 个活跃命中。插入活跃素数不影响 $\phi^-$，因为不同素数区间不相交。记 $\mathcal A$ 为每个活跃区间取恰一个素数所成的积的集合，记 $V_i=\sum_{p\in\mathcal P_i}1/p$、$\mathcal V=\prod_i V_i$。由 §2 的素数估计 $V_i\asymp1$，故 $\mathcal V\asymp_k1$。

### 卷积分解与截断

取 $W=Q^{1/100}$，记 $R_z(u)$ 为 $u$ 的素因子皆大于 $z$ 的指示，令 $P^+(1)=1$。置

$$
\nu=\mu R_z,\quad a_0=\nu\mathbf 1_{u\le W^2},\quad b_0=\nu\mathbf 1_{u>W^2},
\quad f_z(u)=\mu(u)\mathbf 1_{P^+(u)\le z}\mathbf 1_{u\le W}.
$$

每个 $u$ 唯一分解为 $s_ut_u$，其中 $P^+(s_u)\le z$、$R_z(t_u)=1$，两因子互素。因此 $F_z:=\nu*f_z=\mu(u)\mathbf 1_{s_u\le W}$。对粗数，$\nu*R_z=\mathbf 1_{u=1}$ 是 $\sum_{d\mid u}\mu(d)=\mathbf 1_{u=1}$，对含小素因子的 $u$ 则各卷积项为零。于是

$$
\begin{aligned}
F_z &= (2a_0-a_0*a_0*R_z+b_0*b_0*R_z)*f_z \\
&= 2a_0*f_z - A*R_z+b_0*\mathcal B,
\qquad A=a_0*a_0*f_z,\qquad \mathcal B=b_0*R_z*f_z.
\end{aligned}
$$

首个等号来自 $2a_0=2a_0*(a_0+b_0)*R_z$，展开后恰为 $(a_0+b_0)^2*R_z=\nu$，其中平方是卷积平方。固定光滑部后只剩一对有序粗因子的分解，故 $|A(q)|\le\tau(q)$、$|\mathcal B(n)|\le\tau(n)$，支撑分别为 $q\le W^5$ 和 $n>W^2$。首项支撑 $u\le W^3$，与 $U\ge Q/L^2$ 不相交。

以 $h=1/\log z$ 作 Rankin 截断，光滑部过长的整数个数至多

$$
Q\sum_{\substack{s>W\\P^+(s)\le z}}\frac1s
\le QW^{-h}\prod_{p\le z}\bigl(1-p^{-1+h}\bigr)^{-1}
\ll Q L^{O(1)}\exp(-cL^{1-\zeta}).
$$

对充分大 $N$，$h\le1/2$、$p^h\le e$，取对数后由 §1 的素数倒数界知乘积至多固定对数幂。同时 $h\log W=(1/100)L^{-\zeta}\log Q\ge cL^{1-\zeta}$。Type II 截去 $|\mathcal B(n)|>L^C$ 的代价至多

$$
Q L^{-C}\sum_{n\le Q}\frac{\tau(n)^2}{n}\ll Q L^{4-C}.
$$

这里 $\tau^2\le\tau_4$ 可逐素数幂核验，$(j+1)^2\le\binom{j+3}{3}$。对每个固定 $r$ 有 $\sum_{n\le x}\tau_r(n)/n\ll_r(\log(2x))^r$ 和 $\sum_{n\le x}\tau_r(n)\ll_r x(\log(2x))^{r-1}$，分别由展开有序因子后放宽各因子上界，以及固定前 $r-1$ 个因子后计数最后一个因子得到。Type I 项转到 §4。

### 盒、标签与余因子

Type II 中 $U=mn$，$m,n>W^2$。规定 $\alpha_m$ 包含 $\mu(m)R_z(m)\mathbf 1_{(m,N)=1}$，$\beta_n$ 包含截过的 $\mathcal B(n)\mathbf 1_{(n,N)=1}$ 和所需的 $E(n)$。两个单位掩码正好实施 $(U,N)=1$。条件 $(V,Q)=1$ 由 $(U,Q)=1$ 自动满足，保留 $(V,g)=1$。取二进盒 $m\in(M,2M]$、$n\in(B_0,2B_0]$ 并写 $X=MB_0$。仅保留碰到实际 $U$ 区间的盒，故

$$
M,B_0\ge N^\delta,\quad \delta=1/200,qquad Q/(4L^2)\le X\le Q.
$$

这些盒子数为 $O(L^2)$。物理子区间可用其两个半整数端点 $b_-,b_+$ 在 $\Re s=1/L$、高度 $N^4$ 处用截断 Perron 核分离，端点可取在 $[X-1,4X+1]$。对各整数积 $K\in(X,4X]$，有 $|b_\pm-K|\ge1/2$，因而 $|\log(b_\pm/K)|\gg Q^{-1}$，核截断误差为 $O(Q/N^4)$（§4 给出所用核公式）。每盒绝对系数和为 $O(XL^C)$，故合计是幂次节省。将 $(b_\pm/K)^s$ 分给两个坐标和一个全局因子，采用 $(b_\pm/X)^s(m/M)^{-s}(n/B_0)^{-s}$，各模长一致有界，实幂变差一致有界，虚幂指数至多 $N^4$。每个积分的 $L^1$ 代价为 $O(L)$。所以分离后第一系数为

$$
\alpha_m=\mu(m)R_z(m)\mathbf 1_{(m,N)=1}\,m^{it_0}w_m(m),\qquad
|t_0|\le N^4,\qquad \|w_m\|_\infty+\operatorname{Var}(w_m)\ll1,
$$

忽略相位归一化所给的常模因子，第二系数仍 $\ll L^C$。因而 $V=Q-mn$ 的正性可以后续由正余因子条件实施。

某个活跃 $p$ 的平方若整除 $V$，因为粗的 $m$ 与 $p$ 互素，固定 $m$ 后 $n$ 在模 $p^2$ 的唯一类中，盒内至多 $O(X/p^2)$ 对。用了 $p^2=N^{o(1)}\ll B_0$，故舍入可吸收。对 $p>e^{\lambda_1}$ 求和，平方条件的删项代价为 $O(XL^{2C}e^{-\lambda_1})$。对活跃素因子只出现一次的项，令

$$
c(q_0)=\frac{\mu(q_0)\phi^-(q_0)\mathbf 1_{(q_0,g)=1}}
 {\prod_{i=1}^k(1+\omega_{\mathcal P_i}(q_0))}
 \quad(q_0>0),
\qquad
\omega_{\mathcal P_i}(v)=\#\{p\in\mathcal P_i:p\mid v\}.
$$

若 $V$ 缺某一活跃命中，下式两边为零。否则对每一个选取的 $a_{\rm lab}\in\mathcal A$、$a_{\rm lab}\mid V$，置 $q_0=V/a_{\rm lab}$，分母恰为可选标签数，且 $\mu(V)=(-1)^k\mu(q_0)$。这给精确恒等式

$$
\mu(V)\phi(V)\mathbf 1_{(V,g)=1}
=(-1)^k\sum_{\substack{a_{\rm lab}\mid V\\a_{\rm lab}\in\mathcal A}}c(V/a_{\rm lab}).
$$

若允许被删活跃平方再次进入右端，其绝对值仍至多 $1$，因为每个 $1+\omega_{\mathcal P_i}(q_0)$ 至少为 $\omega_{\mathcal P_i}(V)$。故重新允许的代价至多同一量级。

取固定光滑单调截止 $\vartheta(t)$，在 $t\le1$ 时为 $1$，在 $t\ge2$ 时为 $0$，令 $\eta(t)=\vartheta(t/2)-\vartheta(t)$、$\eta_Y(t)=\eta(t/Y)$。二进 $Y$ 上望远镜求和给 $\sum_Y\eta_Y(t)=1$。在 $\eta_Y$ 支撑上 $Y\le a_{\rm lab}\le4Y$，$L^\alpha\ll\log Y\ll_kL^\beta$，故至多 $O(L)$ 个标签尺度。标签方程及两对的配对方程为

$$
mn+a_{\rm lab}q_0=Q,\qquad rs+b_{\rm lab}q_0=Q,\qquad
b_{\rm lab}mn-a_{\rm lab}rs=Q(b_{\rm lab}-a_{\rm lab}).
$$

这里 $r,s$ 是第二对盒坐标。前两式交叉相乘相减给第三式。反向写作 $b_{\rm lab}(Q-mn)=a_{\rm lab}(Q-rs)$。若 $(a_{\rm lab},b_{\rm lab})=1$，Euclid 引理给 $a_{\rm lab}\mid Q-mn$、$b_{\rm lab}\mid Q-rs$，两个整数商相等。这给唯一的共同整数 $q_0$。它为正当且仅当 $mn<Q$，也等价于 $rs<Q$。平方展开中共享素数的标签仍用共同整数余因子的定义，§6 给出其删除代价。

写

$$
S_Y(q)=\sum_{mn+a_{\rm lab}q=Q}\eta_Y(a_{\rm lab})\alpha_m\beta_n,
\qquad \mathcal R_Y=\mathcal V^{-2}\sum_{q\in\mathbb Z}|S_Y(q)|^2,
$$

其中求和保留盒、标签及系数支撑。固定单标签 $a_{\rm lab}$ 后，盒约束 $mn\in(X,4X]$ 使有符号的余因子处在长度至多 $3X/a_{\rm lab}$ 的区间，整数数至多 $1+3X/a_{\rm lab}=O(X/Y)$。另一方面，平方前的原盒和只取 $q>0$，所有标签合并后仍有 $q<Q/Y$，所以可 Cauchy–Schwarz 得

$$
\left|\sum_{q>0} c(q)S_Y(q)\right|
\le \sqrt{Q/Y}\,\mathcal V\,\mathcal R_Y^{1/2}.
$$

这里右端可取所有整数 $q$ 的平方和，左端保留正性。若两弧合得 $\mathcal R_Y\ll XYL^{-E}$，此盒因而贡献 $O_k(\sqrt{QX}L^{-E/2})$。相对 $X L^{-E/2}$ 的比至多 $2L$，因为 $Q\le4L^2X$。


## §4　全剩余类的 GRH Type I 估计

以下用 $\log$ 表示自然对数。$\chi$ 一律在模数的非单位上取零。先给出本节和 §5 共用的解析推导。

### 4.1　零自由半平面上的对数估计

设 $\chi_*$ 是模 $f$ 的本原特征，定义
$$
 H(s)=
 \begin{cases}
 L(s,\chi_*),& \chi_*\text{ 非主},\\
 \dfrac{s-1}{s+1}\zeta(s),&f=1 .
 \end{cases}
$$
对非主特征，周期和为零，故 $A(u)=\sum_{n\le u}\chi_*(n)$ 满足 $|A(u)|\le f$；分部积分给出
$L(s,\chi_*)=s\int_1^\infty A(u)u^{-s-1}\,du$，在 $\Re s>0$ 局部一致收敛。对 $\zeta$ 同理由 $\lfloor u\rfloor=u-\{u\}$ 得
$\zeta(s)=s/(s-1)-s\int_1^\infty\{u\}u^{-s-1}\,du$，留数为 $1$。因此 $H$ 在 $\Re s>1/2$ 全纯，GRH 保证它无零点，且对固定 $\eta>0$ 在 $\Re s\ge 1/2+\eta$ 有
$$
 |H(s)|\ll_\eta f(2+|s|).
$$
令 $s_c=2+it$，取 $\log H$ 的分支，在 $\Re s>1$ 与绝对收敛的 Euler 对数一致；主特征再加 $\log(s-1)-\log(s+1)$，两项在该区域各取右半平面分支。Euler 对数在 $s_c$ 有绝对常数界，主特征的两对数之差也有绝对常数界。

写 $M(R)=\sup_{|s-s_c|\le R}|\log H(s)|$。Borel–Carathéodory 不等式给出，若 $r<R<3/2$，
$$
 M(r)\le \frac{2r}{R-r}\sup_{|s-s_c|\le R}\Re\log H(s)
             +\frac{R+r}{R-r}|\log H(s_c)|.
$$
事实上，对全纯函数 $f$ 置 $g=f-f(s_c)$ 与 $A=\sup\Re g$。当 $A>0$ 时，$g/(2A-g)$ 在外盘内模至多一且在中心消失，Schwarz 引理给内盘上的界 $r/R$，从而 $|g|\le2Ar/(R-r)$。当 $A=0$，调和最大值原理给 $g=0$。把 $f=\log H$ 代回即得所写不等式。
故固定 $r<R<3/2$ 时 $M(r)\ll_{r,R}\log(2f(|t|+3))$。对 $0<v<1/2$，圆盘半径 $1-v$ 全在 $\Re s\ge1+v$；Euler 对数的绝对值不超过 $\log\zeta(1+v)\le\log(1+1/v)$。主特征的对数差在此盘内也为 $O(\log(2/v))$，因为 $|s-1|\ge v$、$|(s+1)/(s-1)|\le 1+2/v$，两项的辐角差绝对值不超过 $\pi$。Hadamard 三圆定理用于全纯函数 $\log H$，给出
$$
 M(r_1)\le M(r_0)^{1-\vartheta}M(r_2)^\vartheta,\qquad
 \vartheta=\frac{\log(r_1/r_0)}{\log(r_2/r_0)}
 \quad(0<r_0<r_1<r_2).
$$
证明是在内外圆之间用最大值原理比较 $\log|f(s)|$ 与 $\log|s-s_c|$ 的仿射函数，该函数在两个边界分别等于 $\log M(r_0),\log M(r_2)$。$\log|f|$ 为次调和函数，零点处取 $-\infty$，恒为零的函数可直接处理。固定 $0<\eta<1/4$，用 $r_0=3/4$、$r_1=3/2-\eta$、$r_2=3/2-\eta/2$，并在 Borel–Carathéodory 中用 $R=3/2-\eta/4$。于是对 $1/2+\eta\le\sigma\le2$，
$$
 |\log H(\sigma+it)|\ll_\eta (\log(2f(|t|+3)))^{\vartheta_\eta},\qquad
 0<\vartheta_\eta<1.
$$
取倒数时主特征多出因子 $(s-1)/(s+1)$，在 $\Re s>0$ 其模至多 $1$；在 $s=1$ 倒数以零延拓。

若 $\chi$ 模 $q$ 由 $\chi_*$ 诱导，Euler 乘积给出
$L(s,\chi)=L(s,\chi_*)\prod_{p\mid q,\,p\nmid f}(1-\chi_*(p)p^{-s})$，其有限乘积延拓到 $\Re s>0$ 且无零点。设 $q\le N^K$，其中 $K$ 固定。若 $\sigma\ge1/2+\eta$，有限乘积的倒数绝对值的对数至多
$$
 O_\eta\Big(\sum_{p\mid q}p^{-1/2-\eta}\Big)
 \ll_{K,\eta} L^{1-2\eta}+L^{-2\eta}.
$$
这里 $p\le L^2$ 的部分以整数和控制，大素数部分用 $\omega(q)\le K L/\log 2$。综上，在 $q,|t|+3\le N^{O(1)}$ 与 $1/2+\eta\le\sigma\le2$ 上，任意固定 $\upsilon>0$ 均有 $1/L(\sigma+it,\chi)\ll_{\eta,\upsilon}N^\upsilon$；隐含常数可依赖这里固定的多项式次数。

### 4.2　截断 Perron 与特征素数和

记 $y>0$，$c>0$，$T\ge2c$。截断积分 $(2\pi i)^{-1}\int_{c-iT}^{c+iT}y^s\,ds/s$ 与 $\mathbf1_{y>1}$ 之差在 $y\ne1$ 时为
$$
 O\!\left(y^c\min\{1,(T|\log y|)^{-1}\}\right).
\tag{4.1}
$$
无限积分按对称极限取值，向左或向右闭合，只有 $y>1$ 时穿过 $s=0$。对两端尾部各分部积分一次，界为 $O(y^c/(T|\log y|))$。在 $|\log y|\le T^{-1}$ 时，把积分合并成余弦与正弦两项：前者用 $\int_0^\infty c/(c^2+t^2)\,dt=\pi/2$，后者用 $|\sin(t\log y)|\le t|\log y|$，给出 $O(y^c)$。该范围若 $y>1$，还有 $1\le y^c$，得到 (4.1)。

对系数满足 $|u_n|\le(\log(2n))^j$ 的绝对收敛 Dirichlet 级数（只需 $j=0,1$），在半整数 $x\ge3/2$ 用 $c=1+1/\log(2x)$。逐项应用 (4.1)，总误差
$O_j(x(\log(2x))^{j+1}/T)$。确切地说，$x/2<n<2x$ 有 $|\log(x/n)|\gg |x-n|/x$，半整数间距给出调和和 $O(\log(2x))$；区间外 $|\log(x/n)|\gg1$，并且
$\sum_n(\log(2n))^j/n^c\ll_j(c-1)^{-j-1}$，由积分比较得到。任意整数截止点可以取保留同一组整数的半整数端点。

还可用同一等式推导本稿的素数标签界。固定 $\sigma\ge3/4$ 至 $2$，上面的对数圆盘估计和 Cauchy 导数估计给出 $H'(s)/H(s)\ll\log(2f(|t|+3))$。例如中心仍取 $2+it$，先用 Borel–Carathéodory 在半径 $1.3$ 上控制 $\log H$，再在 $|s-(2+it)|\le1.25$ 用半径 $0.04$ 的 Cauchy 圆。有限 Euler 因子的对数导数绝对值由 $O(\sum_{p\mid q}\log p)=O(\log(2q))$ 控制。故 $-L'/L$ 除了主特征在 $s=1$ 的简单极点外，在移线区域界为 $O(L)+O(\mathbf1_{\chi=\chi_0}/|s-1|)$，其留数为 $1$。Euler 对数逐项微分给出级数 $\sum_n\Lambda(n)\chi(n)n^{-s}$。取 $T=N^6$，从 $c$ 移至 $3/4$，留数给 $\mathbf1_{\chi=\chi_0}x$；水平两边总界 $O(x L/T)$，竖边 $O(x^{3/4}L\log(2T))$，截断误差如上。故对 $3/2\le x\le 4N$、$q\le N^{O(1)}$，
$$
 \sum_{n\le x}\Lambda(n)\chi(n)=\mathbf1_{\chi=\chi_0}x+O(x^{3/4}L^{O(1)}).
\tag{4.2}
$$
半整数修正主项至多 $1$。高次素数幂数至多 $\sqrt x\log x/\log2$，各项不超过 $\log x$。非主特征因此满足 $\sum_{p\le x}\chi(p)=O(x^{3/4}L^{O(1)})$，由离散 Abel 求和去掉 $\log p$。用 $q=1$、$N=\max(3,\lceil x\rceil)$，同一个证明给 $\sum_{p\le x}\log p=x+O(x^{3/4}\log^{O(1)}(2x))$。在 $(e^\lambda,e^{2\lambda}]$ 用权 $1/(u\log u)$ 做 Abel 求和，主积分为 $\int_{e^\lambda}^{e^{2\lambda}}du/(u\log u)=\log 2$，两边界和误差积分均为 $O(e^{-\lambda/4}(1+\lambda)^{O(1)})$。此外在 $[2,X_0]$ 用此式积分可得 $\sum_{p\le X_0}(\log p)/p\ll\log(2X_0)$。只需上界 $\sum_{p\le X_0}1/p\ll1+\log\log(3X_0)$ 时，也可直接用 $\sum_{p\le X_0}1/p\le e\log\zeta(1+1/\log X_0)$（$X_0\ge2$）。

### 4.3　非单位剩余类与总模数预算

在 $q\le N^{O(1)}$ 及 $x\le Q+1$ 的范围，$x<3/2$ 时至多有一项。其余由绝对 Euler 乘积
$\sum_n\mu(n)\chi(n)n^{-s}=1/L(s,\chi)$。在 (4.1) 取 $T=N^6$，将有限矩形从 $c$ 移至 $1/2+\eta$，全程无极点。右边 $\sigma=c$ 在 $x\ge3/2$ 时小于 $2$。竖边至多 $O(x^{1/2+\eta}N^\upsilon\log(2T))$，水平边 $O(xN^\upsilon/T)$，误差 $O(x\log(2x)/T)$。由于 $Q=N^{1-o(1)}$ 且 $x\le Q+1$，给定 $\xi>0$ 后可先取 $\eta,\upsilon<\min(\xi/8,1/8)$，吸收对数，得到 $O_\xi(Q^{1/2+\xi})$。

对任意 $b\bmod m_0$，设 $d=(b,m_0)$，包括 $b=0$ 时 $d=m_0$。若 $d$ 含平方因子，则该类的每项 Möbius 函数为零。其余情形置 $m'=m_0/d$，并写 $n=du$。条件化为 $u\equiv b/d\bmod m'$，右边是单位类，且
$\mu(du)=\mu(d)\mu(u)\mathbf1_{(u,d)=1}$。乘上模 $d$ 主特征 $\chi_{0,d}(u)$，再按模 $m'$ 的单位群正交，总式为
$$
 \frac{\mu(d)}{\varphi(m')}
 \sum_{\chi\bmod m'}\overline{\chi(b/d)}
       \sum_{u\le x/d}\mu(u)\chi(u)\chi_{0,d}(u).
$$
乘积特征的模数至多 $\mathrm{lcm}(m',d)\le m_0$，平均的系数绝对总质量为 $1$。模 $1$ 的群按单元素群处理。由上段，任意类及任意子区间均有单模界 $O_\xi(Q^{1/2+\xi})$。

现在对盒前的 Type I 项写 $U=q_{\mathrm I}h$，$q_{\mathrm I}\le W^5$，系数绝对值至多 $\tau(q_{\mathrm I})$，$R_z(h)=1$。第一参数的 $1,E$ 掩码因模式素数都小于 $z$，可在 $q_{\mathrm I}$ 上固定；$(q_{\mathrm I},N)=1$。暂去 $(h,N)=1$ 的误差只来自素数 $\ell\mid N,\ \ell>z$，至多
$$
 \sum_{\substack{\ell\mid N\\\ell>z}}\ \sum_{q_{\mathrm I}\le W^5}
 \tau(q_{\mathrm I})\big(Q/(q_{\mathrm I}\ell)+1\big)
 \ll QL^{O(1)}z^{-1}+Q^{1/20+o(1)}.
$$
原先的 $(V,N)=1$ 此时可用 $(V,g)=1$：在原支撑上 $(V,Q)=(U,Q)=1$；对新添点直接按刚才的界计费。

把 $R_z(h)$ 和 $V$ 模式展开。模式的 $3k$ 个命中条件各写作 $1$ 减去未命中指示，得到至多 $2^{3k}$ 个带符号未命中乘积。两个筛都在阶数 $H_{\mathrm I}=\lceil c_{\mathrm I}\log L\rceil$ 截断。若有 $m$ 个命中素数，恒等式 $\sum_{j\le H_{\mathrm I}}(-1)^j\binom mj=(-1)^{H_{\mathrm I}}\binom{m-1}{H_{\mathrm I}}$（$m>0$）给出误差 $\le\binom m{H_{\mathrm I}+1}$。曾保留或刚越界的平方自由除数均 $\le z^{H_{\mathrm I}+1}=Q^{o(1)}$。它们的倒数尾质量为
$O_D(L^{-D})$，因为 $\sum_{p\le z}1/p\ll\log L$，有 $j$ 个因子的质量 $\le(\sum 1/p)^j/j!$，可按所需 $D$ 增加 $c_{\mathrm I}$。第一个筛截断时保留真实模式，逐个数 $h$ 的倍数。第二个筛截断时保留已展开的粗糙筛除数 $d_0\mid h$，其倒数总质量 $\le\prod_{p\le z}(1+1/p)=L^{O(1)}$。对第二个筛除数 $d_v\mid V$，若存在解，则 $(q_{\mathrm I}d_0,d_v)=1$，否则公因子整除 $Q=U+V$，而 $d_v$ 的素数均避开 $N$。所以令 $h=d_0t$，$t$ 在模 $d_v$ 下至多一类，计数 $O(Q/(q_{\mathrm I}d_0d_v)+1)$。两次尾的主项界再乘 $\sum_{q_{\mathrm I}\le W^5}\tau(q_{\mathrm I})/q_{\mathrm I}\ll L^2$；所有取整误差合计 $Q^{1/20+o(1)}$，因为每个 $d_0,d_v$ 的个数各为 $Q^{o(1)}$。这给出任意固定对数节省的 Bonferroni 余项。

最后将 $(V,g)=1$ 展开为 $\sum_{e\mid (V,g)}\mu(e)$。保留的每项固定 $V\equiv Q\bmod q_{\mathrm I}d_0$，且 $V\equiv0\bmod d_v$、$V\equiv0\bmod e$。可解时得到模 $m_0=\mathrm{lcm}(q_{\mathrm I}d_0d_v,e)\le H_*=Q^{1/20+o(1)}$ 的单一剩余类。对固定 $e,m_0$，$m_0/(q_{\mathrm I}d_0d_v)\mid e$，故原模数至多有 $\tau(e)$ 个；固定原模数 $j$，三元组的绝对系数和 $\le \sum_{q_{\mathrm I}d_0d_v=j}\tau(q_{\mathrm I})=\tau_4(j)\le\tau_4(m_0)$，另有至多 $2^{3k}$ 的模式因子。累加 $e$ 的精确重数上界为 $\sum_{e\mid g}\tau(e)=\tau_3(g)=Q^{o(1)}$。最后一个估计也可用 $\tau_3(g)\le g^2$ 和 $g\le\exp((\log L)^2)$。由 $\sum_{m_0\le H_*}\tau_4(m_0)\ll H_*\log^3(2H_*)$，单模界汇总为
$$
 O_{k,\xi}(Q^{11/20+\xi+o(1)})\ll_k Q^{3/4},
$$
例如取 $\xi=1/10$。连同截断余项，Type I 每模式为 $O_D(QL^{-D})$，任意固定 $D$。

## §5　GRH 主弧

### 5.1　近 $1$ 的倒数界及粗 Möbius 移线

取 $h=1/\log z=L^{-\zeta}$、$c_0=1/100$，$\sigma_0=1-c_0h$。对 §4 的 $\log H$ 采用半径 $1.4$ 的圆控制 $1.3$ 的圆，再对内、中、外三个半径
$$
 r_0=1-h,\qquad r_1=1+c_0h,\qquad r_2=1.3
$$
用三圆不等式。大 $N$ 时 $h<1/4$，且
$0<\vartheta=\log((1+c_0h)/(1-h))/\log(1.3/(1-h))\ll h$。
内圆 $M(r_0)\ll\log(2/h)$，外圆 $M(r_2)\ll \log(2f(|t|+3))$。故若 $f,|t|+3\le N^{O(1)}$，中圆
$$
 M(r_1)\ll \log(2/h)\exp(O(h\log L))\ll\log L .
$$
这一步同样覆盖主特征，已乘 $(s-1)/(s+1)$ 消极点。取倒数后该因子模至多 $1$，所以本原倒数界为 $L^{O(1)}$，统一于 $\sigma_0\le \sigma\le 2$。

对任意 $q\le N^K$，包括质因子为初始素数段的任意素数阶乘模数，
$$
 \log\prod_{p\mid q}|1-p^{-\sigma_0}|^{-1}
 \ll \sum_{p\mid q}p^{-\sigma_0}
 \le \exp(2c_0h\log L)\sum_{p\le L^2}\frac1p
       +\frac{K L}{\log 2}\,L^{-2\sigma_0}
 \ll_K 1+\log\log(3L).
$$
用于任意特征时 $|1-\chi_*(p)p^{-s}|\ge1-p^{-\sigma}$，故诱导的 Euler 因子也给 $L^{O(1)}$ 的倒数界。在 $\Re s>1$ 由绝对收敛直接有
$$
 F(s)=\sum_{u\ge1}\frac{\mu(u)R_z(u)\chi(u)}{u^s}
    =\frac1{L(s,\chi)}\prod_{p\le z}(1-\chi(p)p^{-s})^{-1}.
$$
有限乘积无极点于 $\Re s>0$。对 $p\le z$，$p^{c_0h}\le e^{c_0}$，故在 $\sigma\ge\sigma_0$，其倒数模的对数为 $O(\sum_{p\le z}1/p)=O(\log L)$。由此 $F(s)\ll L^{O(1)}$，在 $\sigma_0\le\Re s\le 2$、$|\Im s|\le N^{O(1)}$ 无极点并一致有界。

对 $|t_0|\le N^{O(1)}$，用 (4.1) 在半整数 $x\in[M-1,2M+1]$ 截断 $F(s-it_0)$。选 $T=N^6$，移至 $\sigma_0$。在水平边 $|s|\ge T$、$x^{\Re s}\le e x$，故总界 $O(x L^{O(1)}/T)$。截断误差 $O(x\log(2x)/T)$。竖边上 $\int_{-T}^T|\sigma_0+it|^{-1}\,dt=O(\log(2T))$，且取盒尺度的固定 $\delta>0$ 使 $x\ge N^\delta$，因此该边的界为
$$
 x\,L^{O(1)}\exp(-c_0h\log x)
 \le x\,L^{O(1)}\exp(-c_0\delta L^{1-\zeta}).
$$
任取 $D_m>0$，这些界在盒内给出所有部分和 $O_{D_m}(M L^{-D_m})$，减两个截止和即可处理任意子区间。若在 $M$ 的边缘使用半整数而缩小了一个单位，可预先把尺度下界中的 $\delta$ 减半。对剩余权 $w_m$，离散 Abel 恒等式给出加权和绝对值至多部分和上界乘 $\|w_m\|_\infty+\operatorname{Var}(w_m)$。这也允许对 $m$ 再乘一个多项式高度的纯相位 $m^{iu}$，把 $u$ 并进 $t_0$ 即可。

### 5.2　直接方程的主弧平方型

沿用 §3 的某个盒与标签尺度。为简化本节写 $a,b$ 代表标签，令 $P_1=bmn,\ P_2=ars,\ t=P_1-P_2$，只在 $Q\mid t$ 时使用核。令 $B=L^{A_0}$，在圆周 $\mathbb T$ 上对所有约分的 $h_1/q$、$q\le B$ 取半宽 $2B/Y$ 的弧，联合记为 $\mathfrak M$，补集记为 $\mathfrak m$。弧相离，因为任意两中心相距至少 $B^{-2}$，且 $B^3=o(Y)$。总测度 $O(B^3/Y)$。取偶的光滑 $\psi$，支撑 $[-4,4]$，在 $[-3,3]$ 等于一，取值介于 $0,1$。对 $\mathcal I=\mathbb T,\mathfrak M,\mathfrak m$ 定义
$$
 K_{\mathcal I}(t/Q;a,b)
  =\psi(t/(QY))\int_{\mathcal I} e\big(\theta[t/Q-(b-a)]\big)\,d\theta,\qquad
 e(v)=\exp(2\pi i v).
$$
将三个核依次记为 $K_{\rm raw},K_{\rm maj},K_{\rm min}$。在标签支撑上 $|b-a|\le3Y$，圆周正交性给 $K_{\rm raw}(t/Q;a,b)=\mathbf1_{t/Q=b-a}$，且 $K_{\rm min}=K_{\rm raw}-K_{\rm maj}$。主弧形 $\mathcal M_Y$ 是用 $K_{\rm maj}$ 代替公共余因子约束所得的六重和，包含全部标签对、盒内原系数、平滑标签权和 §3 的归一因子 $\mathcal V^{-2}=O_k(1)$。

设 $\theta=h_1/q+\xi_1$。分解 $q=q_\parallel q_\perp$，前一因子保留 $q$ 中所有底素数整除 $Q$ 的完整素数幂，置 $M_*=Qq_\parallel$。所有 $P_j$ 都是模 $M_*$ 的单位。按 $v\bmod q_\parallel$、$\gamma\in(\mathbb Z/q_\parallel)^\times$ 划分条件 $t\equiv Qv\bmod M_*$、$P_2\equiv\gamma\bmod q_\parallel$。后一个条件上，前一个等价于
$$
 P_1P_2^{-1}\equiv 1+Qv\gamma^{-1}\pmod{M_*}.
$$
因为 $P_2^{-1}$ 和 $\gamma^{-1}$ 模 $q_\parallel$ 相等，乘上 $Qv$ 后模 $M_*$ 相等，右边为单位。用单位群特征正交将此指标展开，所得系数为
$\overline{\chi(1+Qv\gamma^{-1})}/\varphi(M_*)$，两端分别有 $\chi(P_1)$、$\overline{\chi(P_2)}$。$P_2$ 类用模 $q_\parallel$ 的特征展开。CRT 给出
$$
 e_{Qq}(h_1 t)=e_{q_\parallel}(h_1\overline{q_\perp}v)
                  e_{q_\perp}(h_1\overline{M_*}(P_1-P_2)),
 \qquad e_c(u)=e(u/c).
$$
两端中 $bm,ar$ 均为模 $q_\perp$ 的单位，展开例如
$$
 e_{q_\perp}(hn_1 n)=\sum_{\nu\bmod q_\perp}\nu(n_1) \Omega_{\nu}(n),
 \quad \Omega_\nu(n)=\varphi(q_\perp)^{-1}
       \sum_{u\bmod q_\perp}^{*}\overline{\nu(u)}e_{q_\perp}(hun),
$$
其中 $h=h_1\overline{M_*}$，$n_1=bm$，且 $|\Omega_\nu(n)|\le1$；另一端取相反符号。标签相位 $e_q(-h_1(b-a))$ 在单位群上也作同一展开。所用单位性来自标签素数都大于 $B$，粗 $m,r$ 的素因子都大于 $z$。模 $1$ 的公式按单项处理。除主平均 $\chi\bmod M_*$ 外，上述各选择数量分别至多 $q_\parallel^2,q_\parallel,q_\perp^2,q^2$，故总数至多 $B^{10}$，系数绝对值至多 $1$，小特征模数均整除 $q$。

还需拆开连续权。令 $\lambda=X/Q\ll1$、$s_j=\log(P_j/(XY))\in[0,\log16]$，对紧支撑的固定平滑函数 $W_j$ 在该区间取值一。用 Fourier 反演处理
$$
 W_1(s_1)W_2(s_2)\psi\big(\lambda(e^{s_1}-e^{s_2})\big)
        e\big(\xi_1Y\lambda(e^{s_1}-e^{s_2})\big).
$$
其 $j$ 阶偏导 $O_j((1+B)^j)$，故 Fourier 变换的 $L^1$ 范数 $O((1+B)^4)$，在 $\max(|u_1|,|u_2|)>T_0=L^{A_0+3}$ 的尾由分部积分 $j>2$ 次得
$O_j((1+B)^j T_0^{2-j})$。产生的幂 $(P_j/(XY))^{2\pi i u_j}$ 拆入标签、粗因子、第二因子。慢标签相位 $e(-\xi_1(b-a))$ 在各标签范围的变差 $O(B)$。

每个展开项现在是两个标签和与两个积和的特征平均。对积和 $U_\chi=\sum_{j\le4X}u_j\chi(j)$，$|u_j|\ll L^{2C}\tau(j)$。每个剩余类在该区间有 $O(1+X/M_*)=O(1)$ 项，特征正交后在每个类内用 Cauchy–Schwarz，得到
$$
 \frac1{\varphi(M_*)}\sum_{\chi\bmod M_*}|U_\chi|^2
 \ll XL^{4C+3}.
\tag{5.1}
$$
所用 $\sum_{j\le4X}\tau(j)^2\ll X\log^3(2X)$ 来自 $\tau^2\le\tau_4$ 及数有序因子。两端标签和的平凡界为 $O(Y)$。故由 (5.1)、Cauchy–Schwarz 和弧的总测度，Fourier 尾的总界为 $XY$ 乘至多 $L^{4C+13A_0+O(1)}$ 再乘尾范数，任意对数节省均可通过增大固定 $j$ 得到。

若 $\chi$ 与任一端标签的小特征之积在公共单位群上为主，则 $\chi$ 诱导于 $(M_*,q)$。逐素数幂看，从模 $\mathrm{lcm}(M_*,q)$ 的单位群到模 $q$ 的核，投影到模 $M_*$ 后正是到模 $(M_*,q)$ 的核，小特征为一，故 $\chi$ 在这个投影核上也为一。这样的例外特征至多 $\varphi((M_*,q))\le B$。

非例外特征在任一端固定 $k-1$ 个标签素数，乘积记 $b'$，末素数在一个活跃区间与 $[Y/b',4Y/b']$ 的交集。使用 (4.2) 及去除素数幂的估计，在公共模数 $\le NB^2$、长度参数 $x=4Y/b'$ 上，任何子区间的非主特征素数和为 $O(x^{3/4} L^{O(1)})$。移去 $N$ 的素因子只损失 $O(L)$，活跃区间中非空时 $Y/b'\ge e^{L^\alpha}/4$。在 $|u_j|\le T_0$ 上，标签权（平滑截断、慢相位和 Fourier 幂）的总变差为 $L^{O(1)}$，由 Abel 求和保留同一型估计。由于
$\sum_{b'}1/b'\le\prod_{i\ne i_*}\sum_{p\in\mathcal P_i}1/p=O_k(1)$，标签和便是 $O_k(Y L^{O(1)}\exp(-cL^\alpha))$。取一端的此界、另一端的平凡界，对积和用 (5.1)。乘以分离项数、Fourier 范数和弧的总测度，非例外总贡献为 $O_E(XY L^{-E})$。

对例外特征，粗因子上累积的特征等于一个模数整除 $q$ 的特征，原来还有 $(m,N)=1$。暂去该掩码，增加的整数数目至多 $O(LM/z+L)$，因为粗 $m$ 被 $N$ 的素因子整除时，该素因子大于 $z$。此误差为 $O_D(ML^{-D})$。对留下的粗和用 §5.1 与 BV Abel 界，在一个积和端点得到 $O_{D_m}(X L^{C-D_m})$（先求粗因子，第二因子有 $O(B_0)$ 项，各项至多 $L^C$）。另一个积和及两个标签和用平凡界 $O(XL^C),O(Y),O(Y)$。又 $1/\varphi(M_*)\ll L/Q$，因为 $\log(M_*/\varphi(M_*))\ll\sum_{p\mid M_*}1/p\ll 1+\log\log(3L)$（按 $L^2$ 分开，参见 §5.1）。故例外贡献至多
$$
 L^{2C+1-D_m}B^{1+10+4+3}\frac{X^2Y^2}{QY}
 \ll XY L^{2C+1+18A_0-D_m},
$$
其中四个 $B$ 幂分别来自例外数、展开项数、Fourier 范数和弧测度。取固定 $D_m>E+2C+18A_0+2$。综上，
$$
 |\mathcal M_Y|\ll_E XYL^{-E}.
\tag{5.2}
$$

## §6 直接方程的根点计数、历史算子与小弧

固定一个切片、一个典型模式、一个 Type II 盒和一个标签尺度 $Y$。令两边尺度为 $M,B_0$，$X=MB_0$。取固定 $\delta>0$ 使 $M,B_0\ge N^\delta$，并用 $Q/(4L^2)\le X\le Q$。下文 $Z=Y$。活跃素数区间为 $\mathcal P_i$，其对数端点依次为 $\lambda_i,2\lambda_i$，$\lambda_1\ge L^\alpha$、$\lambda_{i+1}\ge8\lambda_i$、$\lambda_k\ll_k L^\beta$。令 $V_i=\sum_{\ell\in\mathcal P_i}1/\ell\asymp1$、$\mathcal V=\prod_i V_i$。所有这些素数与 $N$ 互素。每个标签 $a\in\mathcal A$ 由每区间一个素数相乘得到，$\eta_Y(a)$ 支撑在 $[Y,4Y]$，且 $L^\alpha\ll\log Y\ll_k L^\beta$。设 $|\alpha_m|,|\beta_n|\ll L^C$，$\alpha_m$ 支撑在 $z$-粗整数，两个系数都支撑在 $Q$ 的单位上，并约定零延拓。记
$$
S_Y(q_0)=\sum_{mn+a q_0=Q}\eta_Y(a)\alpha_m\beta_n,\qquad
\mathcal R_Y=\mathcal V^{-2}\sum_{q_0\in\mathbb Z}|S_Y(q_0)|^2 .
$$
采用第 5 节的核 $K_{\rm raw},K_{\rm maj},K_{\rm min}=K_{\rm raw}-K_{\rm maj}$，参数 $B=L^{A_0}$，连续截断 $\psi(u/Y)$，整参数 $u=(bmn-ars)/Q$。在标签支撑上 $K_{\rm raw}(u;a,b)=\mathbf 1_{u=b-a}$，$K_{\rm maj}$ 支撑于 $|u|\le4Y$ 且 $|K_{\rm maj}|\ll B^3/Y$。$\mathcal M_Y$ 是同样归一化的主弧六重和，仅要求 $Q\mid bmn-ars$。目标为每个固定 $E>0$ 证明 $|\mathcal R_Y-\mathcal M_Y|\ll_E XYL^{-E}$。

**绝对误差与物理算子。** 先列出四个计数。其一，固定 $a,b$，在 $mn,rs\le4X$ 上，条件 $Q\mid bmn-ars$ 对任一个乘积固定后给另一个乘积一个模 $Q$ 类，每行每列 $O(1+X/Q)=O(1)$ 项。乘上因子分解重数 $\tau(mn)\tau(rs)$，由逐对 Cauchy–Schwarz 及 $\sum_{j\le4X}\tau(j)^2\ll XL^3$，得 $O(XL^3)$。若一端乘积被指定素数 $\ell$ 整除，则该端二次矩 $\sum_{\ell\mid j,\ j\le4X}\tau(j)^2\ll (X/\ell)L^3$，因为 $\tau(\ell h)\le2\tau(h)$，故总计数再乘 $\ell^{-1/2}$。

其二，固定 $a$，令 $K=Q-aq_0$ 落在盒内正乘积范围。对所有 $q_0$ 的相应区间，长度 $O(X/Y)$，每个 $e\mid K$ 有解时 $(e,a)=1$，故规定 $q_0$ 的一个模 $e$ 类。逐整数 $\tau(K)^2\le\tau_4(K)$，在四个有序因子中指定一个最大因子，剩余三个之积至多 $K^{3/4}$，故
$$
\sum_{q_0}\tau(K)^2\le
4\sum_{e\le(4X)^{3/4}}\tau_3(e)\bigl(O(X/(Ye))+1\bigr)
\ll (X/Y)L^3+X^{3/4}L^2
\ll (X/Y)L^3.
$$
若 $\ell\nmid a$ 且 $\ell\mid K$，先将 $q_0$ 限制到模 $\ell$ 一类，然后 $K/\ell$ 是步长 $-a$ 与截距互素的等差数列。相同计算把上界替换为 $O((X/(Y\ell))L^3)$，因为 $Y,\ell=N^{o(1)}$、$X\ge N^{1-o(1)}$。这些 $\tau_j$ 和平方和估计由逐有序因子求和得到。

其三，共用一个活跃素数的标签对数至多 $\sum_{\ell\ge e^{\lambda_1}}\lfloor4Y/\ell\rfloor^2\ll Y^2 e^{-\lambda_1}$。用上一段 Cauchy–Schwarz 估其原始平方项，用第一段和 $B^3/Y$ 估其主弧项，连同系数均为 $O_A(XYL^{-A})$，任意固定 $A$。标签 $a,b$ 现已互素，整数公共余因子与行列式等价。原始项有 $mn\equiv Q\bmod a$、$rs\equiv Q\bmod b$，因此 $(a,n)=(b,s)=1$。对主弧也去掉这两类违例，按第一段的 $\ell^{-1/2}$ 改进给同一误差。若 $bmn=ars$，则 $b\mid s$，因为 $(a,b)=1$ 且 $r$ 粗，这已被去掉。因而留下的分析中 $0<|u|\le4Y=o(z)$。

其四，在每个区间独立有放回地抽取 $J=\lfloor L^\jmath\rfloor$ 个有序辅助素数，单槽概率 $1/(\ell V_i)$，令 $d$ 为全部乘积，$D$ 为满足 $D\le d<2D$ 的二进尺度。丢掉 $d$ 非平方自由或 $(d,ab)>1$ 的样本，概率总和 $\ll_k(J+1)^2 e^{-\lambda_1}$。去掉 $(d,ns)>1$ 所对应的项，对每个被指定的辅助素数按第一、二段的 $\ell^{-1/2}$ 改进，再按槽概率求和。乘上第一、二段给出的未删除绝对上界 $O(XYL^{4C+3}(1+B^3))$，总误差仍为 $O_A(XYL^{-A})$。

设 $A_D^{\rm box}=DYM$，根点盒
$$
\mathcal B_D=[A_D^{\rm box},16A_D^{\rm box}]\times[B_0,2B_0].
$$
物理状态 $(\mathbf v,c)$ 的 $\mathbf v=(x,y)^{\mathsf T}$ 是盒中整数本原点、两坐标都是模 $Q$ 的单位，$c\mid x$ 且 $c$ 是无平方因子的积，在每个活跃区间恰含 $J+1$ 个不同活跃素数。给每状态同一质量 $\kappa_J=((J+1)!)^k\mathcal V^{-J-1}$。令
$$
f_D(\mathbf v,c)=\overline{\alpha_{x/c}}\beta_y.
$$
边从 $c$ 每区间移走一个素数，得到标签 $b\mid c$ 和 $d=c/b\in[D,2D)$，权重 $(J+1)^{-k}$，再选 $a\in\mathcal A$ 与 $c$ 互素，权重 $\mathcal V^{-1}$，目标标签 $c'=ad$，要求 $Q\mid\det(\mathbf v,\mathbf v')$。边的其余权重为
$$
\frac Dd\,\eta_Y(a)\eta_Y(b)
K_{\rm min}\left(\frac{\det(\mathbf v,\mathbf v')}{dQ};a,b\right).
$$
因为 $d\mid x,x'$、$(d,Q)=1$，核参数为整数。逆边交换 $a,b$，核满足 $K_{\rm min}(-u;b,a)=\overline{K_{\rm min}(u;a,b)}$，故边算子 $T_D$ 自伴。所有保留项与边一一对应，经由
$$
\mathbf v=(bdm,s)^{\mathsf T},\quad \mathbf v'=(adr,n)^{\mathsf T},
\qquad \det(\mathbf v,\mathbf v')=d(bmn-ars).
$$
若某端坐标有共同素数，则前述删除说明其必整除粗因子，故大于 $z$ 并与 $dQ$ 互素。该素数整除 $u$，与 $0<|u|\le4Y=o(z)$ 矛盾。逆向恢复 $m=x/c,r=x'/c',s=y,n=y'$，本原性保证已去掉的端点整除项不会出现。权重核算为
$$
D^{-1}\kappa_J(J+1)^{-k}\mathcal V^{-1}(D/d)
       =\frac{(J!)^k}{d\mathcal V^{J+2}} .
$$
每个 $d$ 有 $(J!)^k$ 种有序样本表示，故用上述质量定义内积时
$$
\mathcal R_Y-\mathcal M_Y=\sum_D D^{-1}\langle f_D,T_Df_D\rangle+O_A(XYL^{-A}).
\tag{6.1}
$$

**单位斜率格与均匀根点。** 对本原根点 $(x,y)$，取 $0\le x_0<x$ 解 $yx_0\equiv Q\bmod x$，令 $y_0=(yx_0-Q)/x$、$\rho=x_0/x$，并设
$$
G=\begin{pmatrix}x&x_0\\y&y_0\end{pmatrix},\quad
\det G=-Q,\quad
G\mathbf w=\binom{x\tau_\rho(\mathbf w)}{y\tau_\rho(\mathbf w)-Qw_2/x},
\qquad \tau_\rho(\mathbf w)=w_1+\rho w_2.
\tag{6.2}
$$
两列都属于格 $\Lambda_\lambda=\{(u,v)\in\mathbb Z^2:v\equiv\lambda u\bmod Q\}$，$\lambda=yx^{-1}\bmod Q$。该格和 $G\mathbb Z^2$ 指数均为 $Q$，故相等。若 $G\mathbf w$ 的第一坐标是单位，则该点本原当且仅当 $\mathbf w$ 本原。正向反证用 $G$ 乘共同素因子，反向反证用 $\operatorname{adj}G$ 和共同素因子与 $Q$ 互素。物理边的行列式条件恰好是单位斜率相同。

对任意平方自由 $T=N^{o(1)}$、$(T,Q)=1$，任意固定 $C\bmod T$ 满足 $\det C\equiv-Q\bmod T$，及归一化坐标 $(x/A_D^{\rm box},y/B_0,\rho)$ 中任意直角盒 $\Omega$，有
$$
\frac{\#\{\text{本原单位根点于 }\Omega,\ G\equiv C\bmod T\}}{A_D^{\rm box} B_0}
=\frac{\operatorname{vol}(\Omega)}{\zeta(2)|\mathrm{SL}_2(\mathbb Z/T\mathbb Z)|}
 \prod_{\ell\mid Q}\frac{\ell-1}{\ell+1}
 +O(N^{-\delta/1000+o(1)}).
\tag{6.3}
$$
为证此式，先给出所用的初等指数和界。记 $e_c(v)=\exp(2\pi i v/c)$，$S(A,B;c)=\sum_{u\bmod c}^{*}e_c(Au+Bu^{-1})$。若 $c=p$ 且 $(A,B)\not\equiv(0,0)\bmod p$，对所有 $(a,b)\bmod p$ 求 $|S(a,b;p)|^4$。正交性给 $p^2$ 乘满足两对单位有相同和、相同倒数和的四元组数。公共和非零时两对乘积相同，后对至多为前对的两种次序。公共和为零时两对各有至多 $p-1$ 种选择。总数至多 $3(p-1)^2$。变换 $(a,b)\mapsto(at,b/t)$ 的轨道有 $p-1$ 个等值项，故 $|S(A,B;p)|\le 3^{1/4} p^{3/4}$。若 $c=p^v$、$v\ge2$ 且 $p$ 不同时整除 $A,B$，写 $u=u_0+p^{\lceil v/2\rceil}j$。模 $p^v$ 展开 $u^{-1}$ 的一次项，$j$ 的和除非 $Au_0^2\equiv B\bmod p^{\lfloor v/2\rfloor}$ 否则为零。存在解时 $A,B$ 均为单位。奇素数单位平方根模 $p^s$ 至多两个，因为两个根之和与差不能同时被 $p$ 整除。对 $p=2$，$s\le2$ 时至多四个，$s\ge3$ 时以一个根 $v_0$ 相除后，$(u-1)(u+1)\equiv0\bmod 2^s$ 中两因子必有一个恰含一个 2，故 $u\equiv1$ 或 $-1\bmod 2^{s-1}$，至多四个。计入 $u_0$ 的提升，得 $|S(A,B;p^v)|\le4p^{\lceil v/2\rceil}\le4p^{3v/4}$。公共因子 $p^d$ 可降模并乘 $p^d$，两频率全零用 $\varphi(p^v)\le p^v$。CRT 分解后因此有
$$
|S(A,B;c)|\le4^{\omega(c)}c^{3/4}(A,B,c)^{1/4}.
\tag{6.4}
$$

把短边放在第一坐标，记两边尺度 $A_s,B_l$，暂时假定 $A_s=A_D^{\rm box}$。固定 $x\equiv C_{11}\bmod T$、$(x,Q)=1$，写 $T_1=(x,T)$、$T_2=T/T_1$。在 $y,x_0$ 的规定模 $T$ 类上，条件 $y_0\equiv C_{22}\bmod T$ 等价于
$$
 yx_0\equiv A_x:=Q+x C_{22}\pmod{xT_1}.
$$
模 $T_2$ 已由 $\det C=-Q$ 给出，$(xT_1,T_2)=1$。$A_x$ 是模 $xT_1$ 的单位。先对 $(y,Q)=1$ 展开 $\sum_{d'\mid(y,Q)}\mu(d')$。对固定 $d'\mid Q$，置 $y=y_*+d'Tj$、$x_0=C_{12}+Tk$，其中 $y_*$ 在所需的模 $d'T$ 类。两参数模 $x$ 周期内，可用的 $y$ 对应模 $xT_1$ 单位且 $y\equiv C_{21}\bmod T_1$。给定 $y$，$x_0=A_xy^{-1}$ 唯一且自动满足规定的模 $T_1$ 类。在 $p\mid T_1$ 处 $C_{21},C_{12}$ 为单位，因为 $\det C\equiv-Q\not\equiv0\bmod p$。由 CRT 可用参数对恰有
$$
x\prod_{\ell\mid x,\ \ell\nmid T}(1-\ell^{-1}).
$$
此条件也给 $(x,y)=1$。

将两个参数区间按模 $x$ 周期化并作有限 Fourier 展开。非零频率以 $|m|\le x/2$ 表示，归一化系数为 $O((1+|m|)^{-1})$，因为整周期对非零频率贡献零，其余几何级数绝对值至多 $2/|1-e(m/x)|$，最后除以 $x$。零系数为区间实长除 $x$ 加 $O(1/x)$，在长边至多 $O(1+B_l/x)$。以加法正交性投影 $y\equiv C_{21}\bmod T_1$ 后，完成和为模 $xT_1$ 和，频率
$$
m\overline{d'T_2}+h x,\qquad n\overline{T_2}A_x .
$$
这由 $T=T_1T_2$ 在 $e_x(mj),e_x(nk)$ 中代入得到，横杠取模 $xT_1$ 逆元。两频率和模数的公共因子至多 $T_1(m,n,x)$，因为模 $x$ 两乘子是单位。对两个非零频率，将 $(m,n,x)^{1/4}$ 按其因子上界 $\sum_{e\mid(m,n,x)}e^{1/4}$，在 $m,n$ 的两条谐和和中分别抽出 $1/e$，和至多 $\log^2(2x)\sum_{e\mid x}e^{-7/4}$。只有一个频率非零时，相应和至多 $\log(2x)\sum_{e\mid x}e^{-3/4}$ 乘另一零系数。连同 (6.4)，固定 $x,d'$ 的非零频率误差为 $O(x^{3/4+o(1)}T^{O(1)}(1+B_l/x))$。这里及下文固定次幂的 $\tau_j(n)$、固定 $c^{\omega(n)}$ 为 $n^{o(1)}$。可从素数幂乘积分离 $p$ 大于给定阈值与有限小素数得到这个事实。对 $x\asymp A_s$ 与 $d'\mid Q$ 求和并除 $A_sB_l$，误差为 $O(A_s^{-1/4}N^{o(1)})$，因为 $A_s\le B_l$，且 $x,B_l\le N^{1+o(1)}$。

零频率给长边区间长度乘 $\rho$-区间长度乘 $1/(d'T^2)$，再乘 $\prod_{\ell\mid x,\ell\nmid T}(1-\ell^{-1})$。舍入误差对每 $x,d'$ 是 $O(1+B_l/x)$，归一化后总为 $O(A_s^{-1}N^{o(1)})$。故长边的约化密度因子是 $\sum_{d'\mid Q}\mu(d')/d'=\varphi(Q)/Q$。短边用
$$
\prod_{\ell\mid x,\ell\nmid T}(1-\ell^{-1})
=\sum_{\substack{e\mid x\\(e,TQ)=1}}\mu(e)/e
\quad ((x,Q)=1).
$$
每个 $e$ 的短边计数，展开 $(x,Q)=1$ 并用 CRT，主项为短边区间长度乘 $T^{-1}e^{-1}\varphi(Q)/Q$，误差 $O(2^{\omega(Q)})$。带 $\mu(e)/e$ 求和的总舍入误差 $O(2^{\omega(Q)}\log(2A_s))$，主项延伸到无穷的相对尾 $O(A_s^{-1})$。最终三维密度为 $T^{-3}(\varphi(Q)/Q)^2\prod_{\ell\nmid TQ}(1-\ell^{-2})$。$|\mathrm{SL}_2(\mathbb F_\ell)|=(\ell^2-1)\ell$，因为首行可取任一非零行，其后恰有 $\ell$ 行给出指定非零行列式。用 CRT 与欧拉乘积即得 (6.3) 的密度。

当 $B_0<A_D^{\rm box}$，令 $u=Q/(xy)$，互换矩阵 $P=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$，$j=\lceil\rho-u\rceil$，$R_j=\left(\begin{smallmatrix}1&j\\0&-1\end{smallmatrix}\right)$。因为
$$
u\le Q/(DYX)\le 16L^2e^{-L^\alpha}<1/2,
$$
$j$ 只有两值。新归一化矩阵 $G'=PGR_j$，新参数 $\rho'=j-\rho+u\in[0,1)$，$R_j^2=1$、$\lceil\rho'-u\rceil=j$。换元保持行列式，将模 $T$ 类双射为 $PCR_j$，归一化三维变量绝对 Jacobian 为 1。分支边界 $\rho=u$ 导数有界，变换后的盒边界由有限个有界斜率图面组成。用边长 $N^{-\delta/1000}$ 网格，从内外夹逼。边界网格总体积 $O(N^{-\delta/1000})$，枚举 $O(N^{3\delta/1000})$ 个小盒乘短在前时的 $O(N^{-\delta/4+o(1)})$ 误差仍小于前者。由此 (6.3) 在原坐标成立。

**扩大状态空间及好点。** 在每个单位斜率格 $\Lambda_\lambda$ 单独取状态副本，改用该格内本原性，允许坐标非单位，边仍只连接同一格内状态。物理点恰属一个副本，$f_D$ 在新增状态取零，故 (6.1) 保持。用 (6.2) 的相对坐标 $\mathbf w\in\mathbb Z^2$ 时，副本内本原性即 $(w_1,w_2)=1$。核变量为 $-\det(\mathbf w,\mathbf w')/d$。若 $\det(\mathbf w,\widehat{\mathbf w})=1$，在 $G\mathbf w$ 的归一化补全参数是
$$
 \rho_*=\tau_\rho(\widehat{\mathbf w})/\tau_\rho(\mathbf w)\pmod1.
$$
因为 $G\widehat{\mathbf w}$ 给行列式 $-Q$，调整其第一坐标所做的操作是加上 $G\mathbf w$ 的整数倍。几何限制保留 (6.2) 中第二坐标的 $-Qw_2/x$ 项。

对标签 $c$，称状态为好点，当且仅当同时满足以下条件。

1. 对所有可取 $d=c/b\in[D,2D)$ 和整数 $1\le h\le Y^{1/5}$，有 $\|hd\rho_*\|>Y^{-7/10}$。
2. 对每个非空区间集合 $I$，令 $i_*=\max I$，令 $P_<$ 取遍从 $I\setminus\{i_*\}$ 各区间取一个素数的乘积。独立按 $1/(\ell V_i)$ 在 $i\notin I$ 抽素数，乘积记 $T_f$。除去总概率至多 $e^{-\lambda_{i_*}/4}$ 的 $T_f$，同一个 $T_f$ 下不同整数 $dP_<$ 的 $dP_<T_f\rho_*\pmod1$ 两两距离至少 $100e^{-\lambda_{i_*}}$。

固定 $c$，第一条的坏集合 Haar 测度至多 $2(J+1)^kY^{-1/2}$。第二条的候选 $dP_<$ 数至多 $(J+1)^k\exp(2\lambda_{i_*}/7)$，因为 $\sum_{i<i_*}\lambda_i\le\lambda_{i_*}/7$。任一不同候选的差乘 $T_f$ 是非零整数，故一次碰撞测度至多 $200e^{-\lambda_{i_*}}$。按候选对求和加权平均 $T_f$ 后得到 $O_k((J+1)^{2k}e^{-3\lambda_{i_*}/7})$。Markov 除以 $e^{-\lambda_{i_*}/4}$，再遍历 $I$，两条坏集合的总测度为 $O_k(e^{-c_1L^\alpha})$，固定 $c_1>0$。设好点投影为 $\mathsf G$，$A_D=\mathsf G T_D\mathsf G$ 自伴。

**路径配置与网格。** 长度不超过 $2H$ 的路径从根的相对位置 $\mathbf e_1$ 出发。边行列式绝对值 $\ll QDY$。各边斜率变化等于 $\det(\mathbf v_j,\mathbf v_{j+1})/(x_jx_{j+1})$，故相加后 $|w_{j,2}|=|\det(\mathbf v_0,\mathbf v_j)|/Q\ll HDY$。由 $1/16\le\tau_\rho(\mathbf w_j)\le16$ 亦有 $|\mathbf w_j|\ll HDY$。固定每条相对路径的相对点、标签，令 $T$ 为其中出现过的不同活跃素数之积。一个矩阵类 $C\bmod T$ 固定全部活跃标签整除条件。核取决于相对行列式与标签。即使逐点独立列出标签，每步 $(J+1)k$ 个素数，每个至多 $\exp(O_k(L^\beta))$ 选项，$T=N^{o(1)}$。令 $W_1$ 为配置的绝对权重和加一，独立列出每点相对坐标的 $O((HDY)^2)$ 选择，取阶乘权重的绝对上界，得
$$
 \log(TW_1)\ll_k H\bigl(\log(HDY)+(J+1)L^\beta
                +(J+1)\log(J+1)\bigr)
 =O_k(L^{\varrho+\beta+\jmath})=o(L).
\tag{6.5}
$$
各配置可用矩阵类数 $\le T^4=N^{o(1)}$ 也在此预算内，常数乘 4 即可。

将 (6.3) 用在归一化网格边长 $N^{-\delta/8000}$ 的小盒上。位置边界在相应归一化主坐标的导数是 $\tau_\rho(\mathbf w)$，相关区域介于 $1/16$ 和 16。可选大小 $O(1+|\mathbf w|)$ 的 Bézout 补全 $\widehat{\mathbf w}$，未取模的补全参数对 $\rho$ 求导为 $1/\tau_\rho(\mathbf w)^2$，因为行列式是 1。位置边界可按相应主坐标解出，其余导数至多 $N^{o(1)}$。两项好点测试的整数乘数、模 1 分支数、全部可能素数选择数都为 $N^{o(1)}$。第二测试的加权异常概率在相邻分支边界间为常数。因而每配置边界由 $N^{o(1)}$ 个斜率 $N^{o(1)}$ 的图面组成，边界网格总体积 $N^{-\delta/8000+o(1)}$。把至多 $O(N^{3\delta/8000})$ 个小盒的 (6.3) 误差相加，再按 (6.5) 对配置与类求和，总归一化误差 $O(N^{-\delta/8000+o(1)})=O_A(L^{-2AH})$ 对每固定 $A$ 成立。这也适用于单边无闭端条件的路径。

对活跃素数 $\ell$，CRT 使各矩阵分量独立，均匀行列式 $-Q$ 类的第一行核在 $\mathbb P^1(\mathbb F_\ell)$ 上均匀，因为每条线有 $\ell-1$ 个非零消去行，而每个非零第一行可取 $\ell$ 个第二行。相对点本原，故模 $\ell$ 非零。因此每个出现过的 $\ell$ 给出因子
$$
 \frac1{\ell+1}\sum_{\mathcal L\in\mathbb P^1(\mathbb F_\ell)}
 \prod_{j:\ell\mid c_j}\mathbf1_{\overline{\mathbf w_j}\in\mathcal L}.
\tag{6.6}
$$
该因子不超过 $1/(\ell+1)$。

将 $T_D$ 换为 $A_D$ 的误差分解为至多两项，每项一端为坏点，由自伴把坏端放在根端。单边原始核固定 $w_2=d(a-b)$，主弧对 $w_2/d$ 有 $O(Y)$ 种整数选择、各自权重 $O(B^3/Y)$，固定 $w_2$ 由 $\tau$ 限制只有 $O(1)$ 种 $w_1$。按 (6.6) 和有序辅助抽样重新求和，标签总质量至多
$$
 \mathcal V^{-J-2}\prod_i
      \biggl(\sum_{\ell\in\mathcal P_i}\frac1{\ell+1}\biggr)^{J+2}\le1 .
$$
由于坏根测度均匀为 $O_k(e^{-c_1L^\alpha})$，每个 $D$ 的误差除 $DYX=A_D^{\rm box}B_0$ 后为 $O_k(L^{4C}(1+B^3)e^{-c_1L^\alpha})+O(N^{-\delta/8000+o(1)})$。$\log D\ll_k L^{\beta+\jmath}$ 保证最多 $O(L)$ 个尺度，所以
$$
 \mathcal R_Y-\mathcal M_Y
  =\sum_D D^{-1}\langle f_D,A_Df_D\rangle+O_A(XYL^{-A}).
\tag{6.7}
$$

**历史展开。** 根索引只取原物理空间中两坐标为模 $Q$ 单位的本原点 $\mathbf v$。路径中间可经过扩大空间内的状态。对这样的 $\mathbf v$，令 $u_{\mathbf v}$ 为固定该坐标、允许任一标签的状态指示函数。考虑非负矩
$$
 \mathcal T_H=\sum_{\mathbf v}\langle u_{\mathbf v},A_D^{2H}u_{\mathbf v}\rangle
   =\sum_{\mathbf v}\|A_D^H u_{\mathbf v}\|^2 .
$$
这是所有长度 $2H$ 的、回到同一相对位置 $\mathbf e_1$ 的路径之和，终标签可以不同。把 (6.3)、(6.5)、(6.6) 代入，$\mathcal T_H/(DYX)$ 等于相对闭路径和 $\mathcal M_H^{\rm hist}$ 对 $(x/A_D^{\rm box},y/B_0,\rho)\in[1,16]\times[1,2]\times[0,1)$ 的积分，乘 $c(Q)/\zeta(2)$，并加 $O_A(L^{-2AH})$，其中 $c(Q)=\prod_{\ell\mid Q}(\ell-1)/(\ell+1)\le1$。这里已平均活跃素数的矩阵类，无额外模 $r_1,r_2$ 投影。

固定实参数。置 $\nu_i(\ell)=((\ell+1)V_i)^{-1}$、$a_*=\max\nu_i(\ell)\ll_k e^{-\lambda_1}$，有 $\sum_{\ell\in\mathcal P_i}\nu_i(\ell)\le1$。状态为相对点、活跃标签 $c$ 与每区间一组暂离的对 $(\ell,\mathcal L_\ell)$，组为无序集合。所有活跃、暂离素数当下互异，暂离容量取 $M_0=\lceil L^2\rceil$。状态质量为
$$
 \prod_i\Bigl((J+1)!\prod_{\ell\mid c,\ \ell\in\mathcal P_i}\nu_i(\ell)\Bigr)
 \prod_{(\ell,\mathcal L_\ell)\text{暂离}}\nu_i(\ell),
$$
对暂离线用计数测度。转移任选离开后存入记忆的区间集合 $S$ 和从旧记忆返回的区间集合 $I$。每区间先选一个离开素数，归一权 $(J+1)^{-k}$。在 $S$ 内存其当前唯一的线，其他离开素数丢弃，$I$ 中则从旧暂离对取入、移出该记忆，权 $V_i^{-1}$，并核对目标线上归属。无返回的区间选新素数，权 $\nu_i(\ell)$。同一步新存的素数不得在本步返回。$d$ 中共享素数要求源目标同线，留存物理算子的 $D/d$、标签平滑、核、同边互异、点位置与好点筛。令这一步算子为 $\mathsf E_j$，求和遍历 $S,I$。令 $b_0$ 为位置 $\mathbf e_1$ 且空记忆的状态指示函数，则 $\|b_0\|^2\le\prod_i(\sum_\ell\nu_i(\ell))^{J+1}\le1$。

把初始活跃素数也视为新生。要求所有出生值互异。每条普通路径对每个素数的离开，如果后续返回就存入其线，否则丢弃，得到唯一的历史。因此空记忆到空记忆且出生互异的历史恰好对应普通路径，并把对每个素数跨全部出现位置的同线约束完整保留。对出现 $h_\ell$ 段的素数，出生和返回权的乘积为 $\nu_i(\ell)V_i^{1-h_\ell}=V_i^{-h_\ell}/(\ell+1)$，恰为物理路径权乘 (6.6)。初始阶乘、渠道权 $(J+1)^{-k}$ 及 $D/d$ 均相符。最多 $2kH<M_0$ 次存入，容量限制没有删除这类路径。于是
$$
 \mathcal M_H^{\rm hist}
 =\langle b_0,\mathsf E_0\cdots\mathsf E_{2H-1}b_0\rangle_{\text{出生值互异}} .
\tag{6.8}
$$

**粗步界。** 在本原源 $\mathbf w$ 取 $\det(\mathbf w,\widehat{\mathbf w})=1$，目标为 $j_0\mathbf w+j_1\widehat{\mathbf w}$。固定 $j_1$ 时，第一坐标比值在 $[1/16,16]$ 给 $O(1)$ 个 $j_0$。固定标签，原始核给唯一 $j_1$，主弧核给 $O(Y)$ 个 $j_1/d$、各代价 $O(B^3/Y)$。返回槽至多 $M_0^k$，新生和离开权各具质量至多 1，返回权为 $O_k(1)$。求绝对行和得 $O_k(M_0^k(1+B^3))$，指定 $s$ 个新生值再得因子 $a_*^s$。反向边把保存和返回集合交换。正向源质量乘出生权等于反向源质量乘反向出生权：共享、暂离原有、存入与返回的素数保留各自一份 $\nu_i$，仅本来永久消失和出生的素数在逆向互换，阶乘固定。正逆返回权之比为 $\prod_{i\in S}V_i/\prod_{i\in I}V_i\asymp_k1$，线约束相同，于是加权列和有同一粗界。带任意出生指示及单位模相位仍可用同一 Schur 上界 $L^{c_*}$，可取 $c_*=2k+3A_0+10$。此处 Schur 不等式由逐行加权 Cauchy–Schwarz 后交换求和得到，范数上界为最大绝对行和与最大加权列和的几何平均。

**无返回也无存储的步。** 暂许同一活跃区间的新进和移出素数相等。固定 $d$、保持不变的记忆和共享素数的线，按 $w_2/\tau_\rho(\mathbf w)$ 划宽 $DY$ 的条带。该量在一条边上的差为 $\det(\mathbf w,\mathbf w')/(\tau_\rho(\mathbf w)\tau_\rho(\mathbf w'))$，故每条带只需看 $O(1)$ 条邻带，源和目标皆然。对一对非空邻带取其中一个有贡献的好点 $\mathbf w_*$ 作为参考，共享线格是
$$
 h\mathbf w_*+jd\widehat{\mathbf w_*},\qquad (h,j)\in\mathbb Z^2 .
$$
确实，在每个 $\ell\mid d$，本原点 $\mathbf w_*$ 生成该线，行列式条件等价于目标 $\widehat{\mathbf w_*}$ 系数被 $d$ 整除。条带差与位置界给 $|j|\ll Y,\ |h+jd\rho_*|\ll1$，其中 $\rho_*=\tau_\rho(\widehat{\mathbf w_*})/\tau_\rho(\mathbf w_*)$。考虑平面格 $(j/Y,h+jd\rho_*)$，余体积 $1/Y$。当 $|j|>Y^{1/5}$，第一坐标绝对值至少 $Y^{-4/5}$。当 $0<|j|\le Y^{1/5}$，好点第一测试给第二坐标绝对值大于 $Y^{-7/10}$。当 $j=0$ 非零向量长度至少 1。因此最短非零向量长度至少 $Y^{-4/5}$。取最短向量 $v_1$，它本原，可扩为格基。将第二基向量按 $v_1$ 调整使平行投影长度不超过 $|v_1|/2$，垂高 $1/(Y|v_1|)$。第二向量长度至少 $|v_1|$ 说明其角正弦 $\ge\sqrt3/2$，于是两向量长度积 $\asymp Y^{-1}$，均介于 $Y^{-4/5}$ 和 $O(Y^{-1/5})$。映回共享线格，选正向基，行列式为 $d$。两带的相对点都落入一个公共坐标矩形，边长可取 $A',B'$ 满足 $A'B'\asymp Y$、$Y^{1/10}\le A',B'\le Y^{9/10}$，因为有界平面子集在上述基下的两坐标由各基长度的倒数控制。此基下 $\det(\mathbf w,\mathbf w')/d=\det(\mathbf k,\mathbf l)$。

改写成计数测度时，源及目标非共享标签因子分别为 $\eta_Y(b)\sqrt{m(b)}$、$\eta_Y(a)\sqrt{m(a)}$，其中 $m(a)=\prod_{\ell\mid a}\nu_i(\ell)\ll_k Y^{-1}$，来自源与目标状态质量之平方根比乘出生权。几何、好点、标签线条件皆为端点乘子。小弧在变号下不变，核的相位拆为几何 $e(\theta\det(\mathbf k,\mathbf l))$ 与端点标签相位 $e(\pm\theta a),e(\mp\theta b)$。由整数标签频率的正交性，
$$
 \int_{\mathbb T}\sum_{\mathbf k}
 \left|\sum_b\eta_Y(b)\sqrt{m(b)}F(\mathbf k,b)e(\pm b\theta)\right|^2d\theta
 \ll_k Y^{-1}\|F\|^2 .
$$
对 $\psi$ 作 Fourier 反演，变量 $v$ 权 $\widehat\psi(v)$，几何频率改为 $\xi=\theta+v/Y$。标签频率仍在 $\theta$。双边 Cauchy–Schwarz 给固定 $v$ 的范数上界 $O_k(Y^{-1}\sup_{\theta\in\mathfrak m}\|\mathsf U_{\theta+v/Y}\|)$，$\mathsf U_\xi(\mathbf k,\mathbf l)=e(\xi\det(\mathbf k,\mathbf l))$。

若 $|v|\le B$，$\xi$ 离每个分母 $\le B$ 的既约有理数严格大于 $B/Y$。鸽巢原理的有理逼近给既约 $h/q$，$B<q\ll Y/B$、$|\xi-h/q|\le\min(B/Y,q^{-2})$，取逼近高度 $\lceil Y/B\rceil$ 即可。几何矩阵在交换第二个张量顺序后是矩阵 $(e(\xi k_1l_2))$ 与其共轭转置的张量积，范数等于前者范数平方。其 Gram 矩阵绝对行和至多
$$
 \sum_{|h'|\ll A'}\min(B',O(\|h'\xi\|^{-1})) .
$$
按 $q$ 个连续整数分块。每块减去首项相位，逼近 $h/q$ 置换 $1/q$ 网格，块内扰动不超过 $1/q$。因此离整数不超过 $O(1/q)$ 的点只有 $O(1)$ 个，其余第 $j$ 近的距离 $\gg j/q$，块和 $O(B'+q\log(2q))$。乘 $O(1+A'/q)$ 再除 $Y$ 得
$$
 Y^{-1}\|\mathsf U_\xi\|\ll q^{-1}+Y^{-1/10}\log(2Y)+q\log(2q)/Y
 \ll L^{\beta-A_0}+Y^{-1/10}\log(2Y).
$$
当 $|v|>B$，矩形内点数 $O(Y)$ 给平凡范数 $O(Y)$，光滑 $\psi$ 反复分部积分得这部分在除 $Y$ 后为 $O_j(B^{1-j})$ 对每固定 $j>1$。

恢复新进与移出素数不得相同的限制。每个违例至少指定一个出生值等于相应离开值。行和、逆向行和乘 $a_*$，故范数误差 $O_k((1+B^3)a_*)$。对 $d$ 求和使用算子 $F\mapsto((J+1)^{-k/2}F|_{d\mid c,\ c/d\in\mathcal A})_d$，它为收缩，因为每状态被拷贝至多 $(J+1)^k$ 次，原步骤是夹着按 $d$ 分块算子的两次该映射，且每块的 $D/d\le1$。线类和记忆类正交。条带相邻度 $O(1)$，分块 Cauchy–Schwarz 给常数损失，完成整步。

**有返回或存储的步。** 若 $I\ne\varnothing$，固定其最大区间 $i_*$ 中的返回对 $(\ell,\mathcal L_\ell)$ 与新进素数之积 $T_f$。写 $c'=\ell U$，$U=dP_<T_f$。原始核要求 $j_1=c'-c=\ell U-c$，因为相对行列式是负物理行列式除以 $Q$。模 $\ell$，$j_1\equiv-c\ne0$，$j_0$ 变化时的仿射线不经原点，与返回线 $\mathcal L_\ell$ 至多交一点。这给固定的 $j_0\equiv j_*\bmod\ell$，独立于 $U$。第一坐标比值条件随之要求
$$
 U\rho_*\pmod1\ \in\
   \frac{[1/16,16]+c\rho_*-j_*}{\ell}\pmod1 .
$$
弧长小于 $16e^{-\lambda_{i_*}}$。对非异常 $T_f$，好点第二测试保证至多一个 $U$。由于 $(a,c)=1$，有 $d=(c,U)$，从而恢复 $d,b,P_<$，每个返回素数也确定唯一旧记忆槽。若 $I=S=[k]$，没有新生槽，$T_f=1$ 的抽样质量为 1，大于异常容量 $e^{-\lambda_{i_*}/4}$，故 $T_f=1$ 必非异常，仍至多有一个 $U$。每个固定返回对因而保留离开归一化因子 $(J+1)^{-k}$，最大的返回对最多 $M_0$ 个选择。异常 $T_f$ 的质量至多 $e^{-\lambda_{i_*}/4}$，因为出生权不超过抽样权，用 $O_k(M_0^k)$ 的原始核粗行界。总原始核行界为
$$
 O_k\bigl(M_0(J+1)^{-k}+M_0^k e^{-\lambda_1/4}\bigr).
$$
$I=\varnothing$ 时归一化标签权给原始核行界 $O_k(1)$。反向交换 $I,S$。当 $I\cup S\ne\varnothing$，至少一方向保留节省，另一方向至多 $O_k(1)$（取 $\jmath k/2>G_{\mathrm{step}}+3$），故 Schur 给 $O_k(L^{1-\jmath k/2})+O_j(L^{-j})$。

对主弧核固定返回素数 $\ell$。$\ell\nmid d$，故共享线格的上述基模 $\ell$ 可逆。目标返回线在该矩形给一个非零线性条件。固定一个坐标，在另一个系数非零的坐标上只剩一个模 $\ell$ 类，候选数 $O(A'B'/\ell+\max(A',B'))=O(Y(\ell^{-1}+Y^{-1/10}))$。用 $B^3/Y$ 核界消掉 $Y$，其余行权代价 $O_k(M_0^k)$。因此有返回的方向行界比任何固定 $L$ 负幂还小。有存储但无返回可反向使用该结论，另方向至多为粗界，故范数有任意固定对数节省。取 $A_0\ge G_{\mathrm{step}}+\beta+4$、$\jmath k/2>G_{\mathrm{step}}+3$，对全部 $S,I$ 的有限求和及 $K_{\rm min}=K_{\rm raw}-K_{\rm maj}$ 有
$$
 \|\mathsf E_j\|\le L^{-G_{\mathrm{step}}}
\tag{6.9}
$$
对充分大的 $N$ 成立，实参数一致。

**碰撞秩和带符号矩。** 将初始每区间的 $J+1$ 个活跃素数暂时排序，使用单素数权 $\nu_i$，求和恢复阶乘。把每步每区间的可能出生位（含未用位）与初始有序槽依时间排序，合计 $n_*=k(J+1)+2kH$。未用槽配各自唯一、非素数的哑值。对槽位分划 $\pi$ 定义秩 $l(\pi)=n_*-\#\pi$ 和系数 $\mu_\pi=\prod_{P\in\pi}(-1)^{|P|-1}(|P|-1)!$。则
$$
 \mathbf1_{\text{出生值互异}}
 =\sum_\pi \mu_\pi\prod_{P\in\pi}\mathbf1_{\text{块 }P\text{ 内的值相同}} .
$$
固定一个数值配置，每个真实等值类中的可贡献块可各安排成有 $(|P|-1)!$ 种的循环。相应和是该等值类全部置换的符号和，一元素时为 1，至少两元素时与一固定对换配对而为零。秩 $l$ 绝对系数和等于 $n_*-l$ 个循环的置换数，生成式为 $\prod_{j=0}^{n_*-1}(1+jt)$（新元素可自成循环或插于已有 $j$ 个位置），故 $\le n_*^{2l}$。

令 $l_0=\lceil C_0(2H\log L)/\lambda_1\rceil$。秩 $l$ 时，每块首槽之后的每槽必须取已出现值，合共 $l$ 个指定。不同区间或哑值的相等贡献为零。沿时间逐槽暴露初始值和每步新进值，初始质量至多 1，指定初始值给 $\le a_*$ 的因素，每步每区间至多一个出生，指定随后值便用粗步界每槽乘 $a_*$。因此每项绝对值 $\le L^{2Hc_*}a_*^l$。因 $n_*^2 a_*\le e^{-\lambda_1/2}$ 对充分大的 $N$ 成立，高秩总贡献为
$$
 \sum_{l\ge l_0}n_*^{2l} L^{2Hc_*}a_*^l
 \le2 L^{-2H(C_0/2-c_*)}.
$$
低秩中，每个非单块选生成树，每条树边用 $\int_{\mathbb T}e(\theta(v-v'))\,d\theta$ 实现整数槽值 $v,v'$ 相等。每个被标记槽要求真实出生并乘一个单位模相位，初始阶段对排序平均后只是范数至多 1 的乘子，末向量仍为 $b_0$。标记的槽和受影响的步数均至多 $2l$，因为 $|P|\le2(|P|-1)$ 对 $|P|\ge2$。积分前对受影响步用 $L^{c_*}$，其余用 (6.9)。因此低秩总贡献为
$$
 L^{-2HG_{\mathrm{step}}}\sum_{l<l_0}n_*^{2l} L^{2l(G_{\mathrm{step}}+c_*)}
 \le L^{-2HG_{\mathrm{step}}}\exp(o(H)).
$$
其中 $l_0\log L=O(H(\log L)^2/L^\alpha+\log L)=o(H)$。这一步保留小弧核的符号，直到用完算子范数。取 $G_{\mathrm{step}}>E_0+3$、$C_0/2>c_*+E_0+3$，矩近似中取 $A>E_0+2$，即得
$$
 0\le\mathcal T_H\ll DYX L^{-2HE_0}.
\tag{6.10}
$$

**谱 Hölder。** 给定物理点，若 $f_D(\mathbf v,c)\ne0$，因 $\alpha_{x/c}$ 粗，标签 $c$ 必含 $x$ 的全部活跃素数且各一次，故唯一，$f_D=f_D^\circ(\mathbf v)u_{\mathbf v}$ 可逐物理点求和。确切地，取 $f_D^\circ$ 为该物理点有非零系数时的值。若另一个标签也可作为状态，则它缺少某一个活跃素数或包含不同素数，与每区间恰 $J+1$ 个和 $x/c$ 粗的条件矛盾。因此一个有非零值的物理点只有一个标签，其他物理点值为零。又 $\|f_D\|_\infty\ll L^{2C}$，固定 $c$ 的盒计数 $O(DYX/c)$，因为 $c\le x\ll A_D^{\rm box}$，故
$$
  \|f_D\|^2\ll DYX L^{4C},\qquad
  \kappa_J\sum_c c^{-1}\le1.
$$
后一式逐区间对 $J+1$ 个槽排序、任其重复即可。任意物理根在至多 $2H$ 步内可达的物理点，行列式除以 $Q$ 是绝对值 $O(HDY)$ 的整数，固定层的解相差根点的整数倍，因为根物理本原，而其第一坐标和盒边尺度相当，故每层 $O(1)$ 个。可达关系对称，度 $O(HDY)$。

展开 $f_D=\sum_{\mathbf v} f_D^\circ(\mathbf v)u_{\mathbf v}$，置 $g_{\mathbf v}=\|A_D^H u_{\mathbf v}\|$。$\langle A_D^H u_{\mathbf v},A_D^H u_{\mathbf v'}\rangle$ 非零则有一条长 $2H$ 的可达路径。用 Cauchy–Schwarz 得每项 $\le g_{\mathbf v}g_{\mathbf v'}\le(g_{\mathbf v}^2+g_{\mathbf v'}^2)/2$ 的绝对界，按度求和得
$$
 \|A_D^H f_D\|^2\ll L^{4C} HDY\,\mathcal T_H.
$$
对自伴 $A_D$ 在 $f_D$ 的谱测度，将一阶绝对矩对零阶和 $2H$ 阶用 Hölder 插值，得
$$
 |\langle f_D,A_D f_D\rangle|
 \le \|f_D\|^{2-1/H}\|A_D^H f_D\|^{1/H}.
$$
代入 (6.10) 后
$$
 D^{-1}|\langle f_D,A_D f_D\rangle|
 \ll XYL^{4C-E_0}(HDZ)^{1/(2H)}.
$$
$\log(HDZ)\ll_k L^{\beta+\jmath}+\log L$，且 $\beta+\jmath<\varrho$，故 $(HDZ)^{1/(2H)}=O(1)$。在 (6.7) 中按 $O(L)$ 个 $D$ 求和，取 $E_0>E+4C+3$，证明
$$
  |\mathcal R_Y-\mathcal M_Y|\ll_E XYL^{-E}.
\tag{6.11}
$$

## §7 参数闭环与组装

固定外部目标 $0<\varepsilon<1$，并令内部参数

$$
e=\min(\varepsilon/4,1/10),\qquad
\alpha=\jmath=e/4,\qquad \beta=1/2-e,\qquad
\varrho=1/2-e/2,\qquad \zeta=(1+\beta)/2.
$$

特别有 $0<\alpha<\beta<\zeta<1$。逐式计算得

$$
\begin{aligned}
2(\beta-\alpha)&=1-5e/2,\\
\varrho-(\beta+\jmath)&=e/4>0,\\
1-(\varrho+\beta+\jmath)&=5e/4>0,\\
2(\beta-\alpha)-(1-\varepsilon)&=\varepsilon-5e/2\ge3\varepsilon/8>0.
\end{aligned}
$$

下面给出选择各固定精度的顺序。取切片目标 $S\ge3$，盒内弧精度 $E=2(S+8)$，系数截断指数 $C>S+12$，谱精度 $E_0=E+4C+10$，一步精度 $G_{\mathrm{step}}=E_0+5$，主弧半径参数 $A_0=\lceil G_{\mathrm{step}}+\beta+5\rceil$。令

$$
J=\lfloor L^\jmath\rfloor,\quad H=\lceil L^\varrho/2\rceil,\quad B=L^{A_0},
\quad k=\left\lceil\frac{2(G_{\mathrm{step}}+4)}{\jmath}\right\rceil,
\quad c_*=2k+3A_0+10,\quad C_0=2(c_*+E_0+5).
$$

则 $\jmath k/2>G_{\mathrm{step}}+3$、$G_{\mathrm{step}}>E_0+3$、$C_0/2>c_*+E_0+3$。$\beta+\jmath<\varrho$ 保证谱 Hölder 的因子有界，$\varrho+\beta+\jmath<1$ 保证根点均匀化的网格预算为 $o(L)$。各固定常数选择完毕后，再为 Bonferroni 尾、粗 Möbius 移线及 Fourier 截断选取所需精度。由于 $k$ 已固定，$b_{\rm pat}\to\infty$，故所有涉及至少 $3k$ 个区间的约束对充分大 $N$ 同时成立。

由 (5.2) 与 (6.11)，两弧各满足 $O_E(XYL^{-E})$，就有 $\mathcal R_Y\ll_E XYL^{-E}$，并由 §3 得每个盒标签尺度的原和 $\ll\sqrt{QX}L^{-E/2}\le QL^{-E/2}$。有 $O(L^2)$ 个盒、$O(L)$ 个标签尺度、至多 $L$ 个模式，Perron 分离的积分量为 $O(L)$，所以这部分总和为 $O(QL^{-S})$。两种方向只添常数因子。卷积近似和活跃平方删除均有任意固定的对数精度，截断系数在每模式支付一次 $O(QL^{4-C})$。Type I 每模式的 $Q^{3/4}$ 项与余下 Bonferroni 精度也可被 $O(QL^{-S})$ 吸收。按 §3 的 Abel 求和，切片权只添 $\|w\|_\infty+\operatorname{Var}(w)$。

切片求和直接用调和级数界

$$
\sum_{\substack{g\mid N\\ g\le G_{\mathrm{gcd}}}} QL^{-S}
=NL^{-S}\sum_{\substack{g\mid N\\g\le G_{\mathrm{gcd}}}}g^{-1}
\le NL^{-S}\left(1+\log G_{\mathrm{gcd}}\right)
=NL^{-S}\bigl(1+(\log L)^2\bigr).
$$

固定 $A\ge3$ 于双异常筛。由 floor 定义，$2^{-2b_{\rm pat}}\le4L^{-2(\beta-\alpha)}$ 且 $b_{\rm pat}\ll\log L$。置 $\eta=\varepsilon-5e/2>0$。对固定 $r\ge1$，$(\log L)^r L^{-\eta}$ 有界，因为 $t^r e^{-\eta t}$ 在 $t\ge0$ 的最大值为 $(r/(\eta\exp(1)))^r$。取 $r=6k-2$，于是

$$
N2^{-2b_{\rm pat}}b_{\rm pat}^{6k-2}\ll_{\varepsilon}N L^{-1+\varepsilon}.
$$

双异常的 $NL^{-A}$、切片的 $NL^{-S}(1+(\log L)^2)$、最大公因数尾的 $NL^{-1}$ 和两端的 $NL^{-2}$ 均在同一目标界内。论证中对 $N$ 的所有充分大门槛依赖于固定参数，有限多个小 $N\ge3$ 由 $|C_N(w)|\le N\|w\|_\infty$ 纳入常数。将各项加回，得到全体 $N\ge3$ 一致的 $C_N(w)\ll_{\varepsilon,w} N(\log N)^{-1+\varepsilon}$。

**适用范围。** 上述估计向一般单边矩形 $ua+b=N$ 的移植止步于全返回步 $I=S=[k]$，此步需要独立的一步估计。全返回步没有新生素数可以平均，因此部分刷新情形的节省不能直接用于这一项。这里的参数组装仅涉及直接方程 $U+V=Q$。
