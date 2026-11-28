# Dirichlet GRH 下全体整数的定量镜像素数–Möbius 关联

**定理（Dirichlet GRH）。** 假定所有本原 Dirichlet $L$ 函数的非平凡零点都在 $\Re s=1/2$，包括模 $1$ 的 Riemann $\zeta$ 函数。记 $\|w\|_{\mathrm{BV}}=\|w\|_\infty+\operatorname{Var}_{[0,1]}(w)$，并定义 $S_N(w)=\sum_{1\le a<N}\Lambda(a)\mu(N-a)w(a/N)$。对每个 $0<\varepsilon<1/2$，存在只依赖于 $\varepsilon$ 的有效常数 $C_\varepsilon,C'_\varepsilon>0$，使得对所有整数 $N\ge3$ 和所有 $w\in\mathrm{BV}([0,1];\mathbb C)$，
$$
\left|S_N(w)\right|
\le C_\varepsilon\|w\|_{\mathrm{BV}}N(\log N)^{-1/2+\varepsilon},
\qquad
\left|\sum_{p<N}\mu(N-p)\right|
\le C'_\varepsilon\pi(N)(\log N)^{-1/2+\varepsilon}.
$$
这里 $\pi(t)$ 计数 $p\le t$。所有对数均为自然对数。

证明引用同系列 [《定量反射二元 Chowla 定理》](QuantitativeTarget3A_Proof.md) 中逐项证明的解析输入，以下记为 **3A**。具体使用 §§4.1–4.3 的 GRH 对数界、Perron 公式 (4.1)、特征素数和 (4.2) 及全剩余类 Möbius 界，§5.1 的粗 Möbius 移线，以及直接方程的主弧 (5.2) 和小弧 (6.11)。后两条通过它们的平方型和系数假设使用。本文从这些输入推导镜像素数版本。本证明中的粗化与模式分区受 Lü–Wang–Wu 和 Lichtman 的工作启发。 [Lü–Wang–Wu, v1](https://arxiv.org/abs/2610.20242v1) · [Lichtman, v1](https://arxiv.org/abs/2611.28392v1)

配套的 [Lean 4.36.0 证书](ReflectedPrimeMoebius.lean) 验证粗数卷积、系数界、素数幂 gcd 性质、单端参数不等式以及从前缀估计到两个定理结论的推导。条件组装把典型项、异常项和各删项的解析估计作为显式结构 $\texttt{PrefixEstimates}$ 的字段传入。这些字段的数学证明见下文。

## §1 单位约化、两端裁切与粗化

写 $L=\log N$。证明先取充分大的 $N$，§5 处理有限余项及阈值的效性。参数 $\alpha,\beta,\jmath,\varrho,\zeta$ 在 §5 固定，满足 $0<\alpha<\beta<\zeta<1$。置 $z=\exp(L^\zeta)$。令 $R_z(n)=1$ 当且仅当 $n\ge1$ 的每个素因子均大于 $z$，特别地 $R_z(1)=1$。

若 $\Lambda(a)\ne0$ 且 $(a,N)>1$，则 $a=p^j$（$j\ge1$）。任取 $(a,N)$ 的一个素因子，它必须等于 $p$，故 $p\mid N$。对每个 $p\mid N$，在 $p^j<N$ 上至多有 $L/\log p$ 个指数。由 $|\mu|\le1$，删去所有非单位项的代价至多
$$
\|w\|_\infty\sum_{p\mid N}\frac{L}{\log p}\log p
=\|w\|_\infty L\omega(N)
\le \|w\|_\infty L^2/\log2,
$$
其中 $2^{\omega(N)}\le\prod_{p\mid N}p\le N$。取 $U=a,V=N-a$ 就得到单一切片 $g=1,Q=N$ 的直接方程 $U+V=N$，因为 $(U,N)=(V,N)$。这个约化对 $N$ 中素因子的指数没有限制。

裁去 $a<N/L^2$ 或 $N-a<N/L^2$。每侧至多 $N/L^2$ 个正整数，各项绝对值至多 $L\|w\|_\infty$，所以代价至多 $2\|w\|_\infty N/L$。记裁后整数区间为 $\mathcal I_N=[N/L^2,N-N/L^2]\cap\mathbb Z$。

再令 $\lambda_z=\Lambda R_z$。在 $\Lambda$ 的支撑上，$\Lambda-\lambda_z$ 只取在底素数 $p\le z$ 的素数幂上，每个这样的 $p$ 的总权至多 $L$。于是粗化代价至多
$$
\|w\|_\infty \pi(z)L\le \|w\|_\infty L\exp(L^\zeta)
=O_{D,\zeta}(\|w\|_\infty NL^{-D})
\tag{1.1}
$$
对任意固定 $D>0$ 成立。例如当 $L^\zeta\le L/2$ 时，除以 $NL^{-D}$ 后至多 $L^{D+1}e^{-L/2}$，其上界和适用阈值均有效。以上三种删项的预算也适用于任意整数子区间上的无权和。

## §2 单端异常集筛

取 §5 给出的固定参数 $0<\alpha<\beta<\zeta<1$ 和正整数 $k$。记

$$
b=b_{\rm pat}=\left\lfloor\frac{(\beta-\alpha)\log L}{\log 2}\right\rfloor,
\qquad \lambda_j^0=2^{j-1}L^\alpha,\qquad
\mathcal P_j^0=\{p\text{ 素数}:e^{\lambda_j^0}<p\le e^{2\lambda_j^0},\ p\nmid N\}
\quad(1\le j\le b).
$$

这些区间互不相交，且 $2\lambda_b^0=2^b L^\alpha\le L^\beta$。称 $V\ge1$ 命中第 $j$ 个区间，若有 $p\in\mathcal P_j^0$ 整除 $V$。置 $T(V)=1$ 当且仅当 $V$ 命中至少 $3k$ 个区间，再置 $E(V)=1-T(V)$。下文先取 $L\ge2^{3k/(\beta-\alpha)}$，使 $b\ge3k$。较小的 $N$ 在 §5 一并处理。

### 2.1 模式区间的素数密度

本地稿 (4.2) 在模 $1$ 处，取其中的大参数为 $\max(3,\lceil x\rceil)$，给出

$$
\sum_{n\le x}\Lambda(n)=x+O\bigl(x^{3/4}(\log(2x))^A\bigr)
\qquad(x\ge2)
$$

其中 $A$ 为某个绝对常数。对 $p^j\le x$、$j\ge2$，底数 $p\le\sqrt x$，对每个 $p$ 至多 $\log x/\log 2$ 个 $j$，各项权不超过 $\log x$。因此去掉高次幂只花 $O(\sqrt x(\log(2x))^2)$。增大 $A$ 后，$\theta(x)=\sum_{p\le x}\log p$ 满足同一主项和误差。

设 $x=e^\lambda$、$y=e^{2\lambda}$，令 $f(t)=1/(t\log t)$。分部求和给出

$$
\begin{aligned}
\sum_{x<p\le y}\frac1p
&=f(y)\theta(y)-f(x)\theta(x)-\int_x^y\theta(t)f'(t)\,dt\\
&=\int_x^y\frac{dt}{t\log t}
  +O\bigl((1+\lambda)^A e^{-\lambda/4}\bigr)\\
&=\log2+O\bigl((1+\lambda)^A e^{-\lambda/4}\bigr).
\end{aligned}
$$

误差的两个边界项均受 $t^{-1/4}(\log(2t))^A$ 控制。积分误差由 $|f'(t)|\ll t^{-2}$ 和 $\log(2t)\ll1+\lambda$ 界为 $O((1+\lambda)^A\int_x^\infty t^{-5/4}dt)$。将此式应用于 $\lambda=\lambda_j^0$。删去 $p\mid N$ 至多损失 $\omega(N)e^{-\lambda}\ll Le^{-\lambda}$。当 $p>e^{L^\alpha}$ 时，$1/(p-1)-1/p=1/[p(p-1)]$，其总和为 $O(e^{-L^\alpha})$，因为 $\sum_{n>x}n^{-2}\ll x^{-1}$。同一估计适用于 $\sum_{p>e^{L^\alpha}}(p-1)^{-2}$。对任意固定 $D>0$，由于 $L^\alpha\le\lambda_j^0\le L^\beta$，这些误差均为 $O_D(L^{-D})$，对 $j,N$ 一致。因此

$$
\begin{aligned}
\log\prod_{p\in\mathcal P_j^0}\left(1-\frac1{p-1}\right)
&=-\sum_{p\in\mathcal P_j^0}\frac1{p-1}
   +O\left(\sum_{p\in\mathcal P_j^0}\frac1{(p-1)^2}\right)\\
&=-\log2+O_D(L^{-D}),\\
\prod_{p\in\mathcal P_j^0}\left(1-\frac1{p-1}\right)
&=\tfrac12+O_D(L^{-D}).
\end{aligned}
\tag{2.1}
$$

第一行用到 $|\log(1-t)+t|\le 2t^2$（$0\le t\le1/2$），由积分 $-\log(1-t)-t=\int_0^t v/(1-v)\,dv$ 得到。指数化使用 $|e^u-1|\le |u|e^{|u|}$。可用同样的计算得 $\sum_{p\in\mathcal P_j^0}1/p\asymp1$，并且 $\sum_{j\le b}\sum_{p\in\mathcal P_j^0}1/(p-1)\ll\log L$。所有删因子的估计只用 $\omega(N)\le L/\log 2$，从而包含素数阶乘。

### 2.2 素数进程与两种 Bonferroni 截断

本节把坏事件写成 $a\equiv N\pmod q$，其中 $q$ 遍历一组两两互素且与 $N$ 互素的整数模数。§2.3 只用素数模数，§6 还会用与它们互素的小素数平方。若选中一组模数，积为 $d$，则 CRT 等价于一个约化类 $a\equiv N\pmod d$。对 $d=1$ 约定特征群为单元素群。对任意 $d\le N^{O(1)}$ 且 $(d,N)=1$，特征正交给出

$$
\begin{aligned}
\sum_{\substack{1\le a<N\\ a\equiv N\bmod d}}\Lambda(a)
&=\frac1{\varphi(d)}\sum_{\chi\bmod d}\overline{\chi(N)}
       \sum_{a\le N-1}\Lambda(a)\chi(a)\\
&=\frac{N}{\varphi(d)}+O\bigl(N^{3/4}L^{O(1)}\bigr).
\end{aligned}
\tag{2.2}
$$

这里每个特征在非单位上延为零。主特征项由 (4.2) 给 $(N-1)/\varphi(d)$，改写成 $N/\varphi(d)$ 的误差至多 $1$。因 $|\chi(N)|=1$，加权平均的误差至多为单个特征误差的统一上界。对选中模数的子集 $F$，CRT 将模 $d=\prod_{q\in F}q$ 的单位群双射到各模 $q$ 的单位群的笛卡尔积，故 $\varphi(d)=\prod_{q\in F}\varphi(q)$。联合主密度恰为对应局部概率 $g(q)=1/\varphi(q)$ 的乘积。特别地，素数模数 $p$ 禁一个约化类，局部概率为 $1/(p-1)$。

若给定 $a$ 命中 $h$ 个坏事件，令 $B_r(h)=\sum_{j=0}^r(-1)^j\binom hj$，并约定 $\binom hj=0$ 当 $j>h$。若 $h=0$ 则 $B_r(h)=1$。若 $h\ge1$，用 Pascal 恒等式拆开每项并消去相邻项，得 $B_r(h)=(-1)^r\binom{h-1}{r}$。所以偶阶 $B_r$ 逐点上界零命中指示，奇阶 $B_r$ 逐点下界它。两边都可乘 $\Lambda(a)\ge0$ 后求和。令独立伯努利变量 $X_q$ 的成功概率为 $g(q)$，记 $H=\sum_q X_q$ 和 $S_0=\sum_q g(q)$。展开 $\binom Hj=\sum_{|F|=j}\prod_{q\in F}X_q$ 给出

$$
\mathbb P(H=0)=\prod_q(1-g(q)),\qquad
\big|\mathbb E B_r(H)-\mathbb P(H=0)\big|
\le\mathbb E\binom{H}{r+1}
\le\frac{S_0^{r+1}}{(r+1)!}.
\tag{2.3}
$$

第一个不等式用到 $\binom{h-1}{r}\le\binom h{r+1}$（$h>r$），第二个通过展开 $S_0^{r+1}$ 得到，每个互异 $(r+1)$ 元组的乘积出现 $(r+1)!$ 次。若 $S_0\le C_0\log L$，取 $r=2\lceil c\log L\rceil$，两阶 $r,r+1$ 的误差都可压到给定的 $L^{-D'}$。确切地说，对 $m=r+1$ 或 $r+2$，$\log(m!)\ge\int_1^m\log t\,dt=m\log m-m+1$，故 $S_0^m/m!\le(\exp(1)C_0/(2c))^m$。取 $2c\ge \max(2\exp(1)C_0,D'/\log2)$ 即给 $S_0^m/m!\le L^{-D'}$。

把偶阶或奇阶截断在实际的 $a$ 上展开，每个保留子集给出 (2.2) 的一个模数。若所有 $\log q\le L^\beta$，则模数至多 $\exp((r+1)L^\beta)$。由于所用模数两两互素且均大于 $1$，不同子集的积不同，故项数也至多 $\exp((r+1)L^\beta)$。取 $\eta=(1-\beta)/2$，用 $\log L\le L^\eta/\eta$ 得 $(r+1)L^\beta/L=O_{c,\beta}(L^{-\eta})$，其中常数有效。于是两种截断各自的进程误差为 $N^{3/4+o(1)}$。将 (2.3) 用于由 (2.2) 产生的主项，得到零命中质量的上界和下界，公共主项为 $N\prod_q(1-g(q))$，两种误差的绝对上界均为 $O_{D'}(NL^{-D'})+N^{3/4+o(1)}$。所有这些估计在任意满足上述参数限制的模数组上统一成立。

### 2.3 异常质量与典型模式分割

对一个使 $E(N-a)=1$ 的 $a$，把其命中的区间扩充为恰有 $3k-1$ 个区间的豁免集 $J$。固定 $J$ 后，$a$ 在所有 $\mathcal P_j^0$（$j\notin J$）无命中。对这个事件用 §2.2 的偶数阶截断。模数均为模式素数，因而截断模平方自由，满足 $d\le\exp(rL^\beta)$。由 (2.1)，主密度至多

$$
\prod_{j\notin J}\bigl(\tfrac12+O(L^{-2})\bigr)
\ll 2^{-b+3k-1},
$$

因为乘开 $1/2$ 后，所余修正因子之积至多 $\exp(O(bL^{-2}))$。每个 $a$ 至少对应一个 $J$，而 $\Lambda(a)\ge0$。对至多 $\binom b{3k-1}\le b^{3k-1}$ 个 $J$ 求和，并取 §2.2 的 $D'=D+2$，便得

$$
\sum_{1\le a<N}\Lambda(a)E(N-a)
\ll_k N\,2^{-b}b^{3k-1}+O_D(NL^{-D})+N^{3/4+o(1)}.
\tag{2.4}
$$

这里 $b^{3k-1}=O_k((\log L)^{3k-1})\le O_k(L)$，用于吸收误差中豁免集的数目。最后一个误差还吸收了同样的固定次数因子。筛在全区间 $1\le a<N$ 进行。限制到保留的任意整数子区间、单位切片或 $z$-粗支撑时，异常质量只会减少。

对 $T(V)=1$，取它最早命中的 $3k$ 个区间 $j_1<\cdots<j_{3k}$。一个模式的指示 $\phi(V)$ 要求这 $3k$ 个区间命中，要求 $j_{3k}$ 之前其余区间未命中，对更晚的区间无要求。故这些模式不交且并成 $T(V)$，数目至多 $\binom b{3k}\le b^{3k}$。取第 $1,4,\ldots,3k-2$ 个命中区间为活跃区间 $\mathcal P_1,\ldots,\mathcal P_k$，对数左端为 $\lambda_1,\ldots,\lambda_k$。两相邻活跃下标至少相差 $3$，所以 $\lambda_1\ge L^\alpha$、$\lambda_k\le L^\beta$、$\lambda_{i+1}\ge8\lambda_i$。令 $\phi^+$ 只要求活跃区间命中，把剩余条件记作 $\phi^-$，则 $\phi=\phi^+\phi^-$。乘入任意活跃素数都保持 $\phi^-(V)$，因为它的条件来自不同的素数区间。由 §2.1，每个活跃区间的倒数和 $V_i=\sum_{p\in\mathcal P_i}1/p\asymp1$，故 $\mathcal V=\prod_iV_i\asymp_k1$。这些是 §4 标签估计所需的模式假设。

## §3 粗数 Vaughan 恒等式与 Type I

**精确分解。** 本节写 $R=R_z$、$\nu=\mu R$、$\lambda_z=\Lambda R$、$\ell_z=(\log)R$，卷积为 Dirichlet 卷积。设 $\delta_1$ 为其单位。逐素因子检验给 $R(de)=R(d)R(e)$。故对于每个 $n\ge1$，有
$$
(\nu*R)(n)=R(n)\sum_{d\mid n}\mu(d)=\delta_1(n),
\qquad
(\lambda_z*R)(n)=R(n)\sum_{d\mid n}\Lambda(d)=\ell_z(n).
$$
第一项的除数和是 $\prod_{p\mid n}(1-1)$，空积为 $1$。若 $n=\prod_p p^{j_p}$，第二项的除数和是 $\sum_p j_p\log p=\log n$。故 $\lambda_z=\nu*\ell_z$。

取 $u=v=N^{1/50}$，函数下标表示以实阈值截断其整数支撑。按 $\nu=\nu_{\le u}+\nu_{>u}$ 拆开，再对第二部分用 $\ell_z=((\lambda_z)_{\le v}+(\lambda_z)_{>v})*R$，得
$$
\begin{aligned}
\lambda_z
 &=\nu_{\le u}*\ell_z+\nu_{>u}*(\lambda_z)_{\le v}*R
      +\nu_{>u}*((\lambda_z)_{>v}*R)\\
 &=(\lambda_z)_{\le v}+\nu_{\le u}*\ell_z
      -(\nu_{\le u}*(\lambda_z)_{\le v})*R
      +\nu_{>u}*((\lambda_z)_{>v}*R).
\end{aligned} \tag{3.1}
$$
最后一步用了 $\nu_{>u}*R=\delta_1-\nu_{\le u}*R$。在 $N/L^2>v$ 时第一项在 $\mathcal I_N$ 为空。最后一项留到 §4。

**Type I 归约。** 固定一个典型模式 $\phi$ 及任意整数子区间 $\mathcal I\subseteq\mathcal I_N$。式 (3.1) 中间两项去掉符号后均形如
$$
\sum_{\substack{dh\in\mathcal I\\ (d,N)=(h,N)=1}}
 A(d)R(h)f(h)\,\mu(N-dh)\phi(N-dh),             \tag{3.2}
$$
其中第一项 $d\le u,\ |A(d)|\le1,\ f(h)=\log h$，第二项 $d\le uv=N^{1/25},\ f(h)=1$，并且
$$
\left|(\nu_{\le u}*(\lambda_z)_{\le v})(d)\right|
\le \sum_{r\mid d}\Lambda(r)=\log d.
$$
统一令 $H_*=N^{1/25}$。在 (3.2) 的范围内 $|f|\le L$、$|A|\le L$，且
$$
\sum_{d\le H_*}|A(d)|/d\le L(1+\log H_*),\qquad
\sum_{d\le H_*}|A(d)|\le H_*L.
$$
原有 $(V,N)=1$ 由 $(dh,N)=1$ 实施。在真实粗支撑 $R(h)=1$ 上，去掉 $(h,N)=1$，保留 $(d,N)=1$。增加的项中 $h$ 被某个 $\ell>z,\ \ell\mid N$ 整除，故代价至多
$$
L\sum_{\substack{\ell\mid N\\ \ell>z,\ \ell\ \mathrm{prime}}}
\sum_{d\le H_*}|A(d)|\left(\frac{N}{d\ell}+1\right)
\ll (N/z+H_*)L^{O(1)}.                       \tag{3.3}
$$
其中用 $\omega(N)\le L/\log 2$。对新增项直接用绝对值计费。因此展开时可以保留 $\mu(V)\phi(V)$ 而不再额外施加 $(V,N)=1$。

**两层有限展开。** 对有限素数集 $\mathcal P$，写 $R_{\mathcal P}(t)=\mathbf1_{\forall p\in\mathcal P,\ p\nmid t}$。取整数 $H=\lceil c_{\mathrm I}\log L\rceil$，写
$$
P_H(t;\mathcal P)=
\sum_{\substack{e\ \mathrm{squarefree},\ p\mid e\Rightarrow p\in\mathcal P\\\omega(e)\le H}}
 \mu(e)\mathbf1_{e\mid t}.
$$
若 $t$ 命中 $j>0$ 个素数，交错二项式恒等式给 $P_H=(-1)^H\binom{j-1}{H}$。故
$$
\left|R_{\mathcal P}(t)-P_H(t;\mathcal P)\right|
\le \sum_{\substack{e\ \mathrm{squarefree},\ p\mid e\Rightarrow p\in\mathcal P\\\omega(e)=H+1}}\mathbf1_{e\mid t}.
\tag{3.4}
$$
这是因为 $j\le H$ 时差为零，而 $j>H$ 时
$\binom{j-1}{H}\le\binom{j}{H+1}$。$j=0$ 时两边相等。以下两套素数集均含在 $p\le z$ 内。由 3A (4.2) 后的素数倒数上界，
$\sum_{p\le z}1/p\ll 1+\log\log(3z)=O(\log L)$。若 $K\log L$ 是该和的有效上界，则任一套素数集的第 $H+1$ 层除数倒数和至多
$$
\frac{(K\log L)^{H+1}}{(H+1)!}
\le \left(\frac{\exp(1)K\log L}{H+1}\right)^{H+1}.
\tag{3.5}
$$
这里 $j!\ge(j/\exp(1))^j$ 由比较 $\sum_{i=1}^j\log i$ 与 $\int_1^j\log t\,dt$ 得出。任选固定幂次节省，增大固定 $c_{\mathrm I}$ 即可达成。所有阶数至多 $H+1$ 的保留及边界除数都不超过 $Z_{\mathrm I}=z^{H+1}=N^{o(1)}$，因 $(H+1)L^\zeta/L\to0$。

先将 $R(h)$ 按 (3.4) 截断，此时保留真实的 $\phi(V)$。每个边界除数 $d_0\mid h$ 的计数至多 $N/(dd_0)+1$。乘上 $L|A(d)|$ 并求和，误差至多
$$
L N\sum_{d\le H_*}\frac{|A(d)|}{d}
          \sum_{\omega(d_0)=H+1}\frac1{d_0}
+L\sum_{d\le H_*}|A(d)|\,Z_{\mathrm I}.
$$
由 (3.5) 和 $H_*=N^{1/25}$，此为 $O_D(NL^{-D})$，包括 $\log h$ 的成本。

现在展开 $\phi(V)$。把其 $3k$ 个命中条件各写为 $1$ 减去相应的区间未命中指示。分配乘法得到至多 $2^{3k}$ 个带符号的 $R_{\mathcal P}(V)$，其中 $\mathcal P$ 是若干模式区间的并，故所有 $p\in\mathcal P$ 都不整除 $N$。对每项再用 (3.4)。如果 $d_0\mid h,\ d_V\mid V$ 而 $(dd_0,d_V)>1$，任一共同素因子既整除 $dh$ 又整除 $V$，所以整除 $N$，矛盾。可解时令 $h=d_0 t$，则 $dd_0t\equiv N\bmod d_V$ 只给 $t$ 一个类。因而至多有 $N/(dd_0d_V)+1$ 项。第二层尾部的主项由
$$
2^{3k}L N\sum_{d\le H_*}\frac{|A(d)|}{d}
\left(\sum_{\omega(d_0)\le H}\frac1{d_0}\right)
\left(\sum_{\omega(d_V)=H+1}\frac1{d_V}\right)
$$
控制。第一层倒数总和至多 $\prod_{p\le z}(1+1/p)\le\exp(\sum_{p\le z}1/p)=L^{O(1)}$，最后一因子用 (3.5)。舍入误差至多 $2^{3k}L\sum_d |A(d)|\,Z_{\mathrm I}^2=N^{1/25+o(1)}$。适当选择 $c_{\mathrm I}$ 后第二层尾部仍是 $O_D(NL^{-D})$。

**单模求和。** 每一个保留的 $(d,d_0,d_V)$ 若有解，则
$$
V\equiv N\bmod dd_0,\qquad V\equiv 0\bmod d_V
$$
合为模 $dd_0d_V\le H_*Z_{\mathrm I}^2$ 的一条剩余类。$dh\in\mathcal I$ 把 $V$ 限制在一个整数区间。该类可能非单位，直接用 3A §4.3 的全剩余类版本，所有子区间上的 $\mu$ 部分和均为 $O_\xi(N^{1/2+\xi})$。

具体地，在该类上按 $V_1<\cdots<V_t$ 排列，设 $C_j=\sum_{i\le j}\mu(V_i)$。对于 $f(h)=\log h$，令 $f_i=\log((N-V_i)/d)$，则
$$
\sum_{i=1}^t\mu(V_i)f_i=C_t f_t+\sum_{i<t}C_i(f_i-f_{i+1}).
$$
这些 $f_i$ 单调，且 $0\le f_i\le L$，所以右侧至多 $L\max_j|C_j|$ 的绝对值。常权时直接取末尾部分和。保留三元组最多 $H_*Z_{\mathrm I}^2$，每个外系数至多 $L$。连同 (3.3) 和两层误差，每个模式的两块 Type I 共得
$$
O_\xi\!\left(N^{1/2+1/25+\xi+o(1)}\right)+O_D(NL^{-D}).             \tag{3.6}
$$
例如取 $\xi=1/10$，指数主部为 $16/25<1$。该界对整数子区间、模式和全体 $N$ 一致。

## §4 唯一 Type II 块与直接方程的两弧闭合

**长因子与盒。** 式 (3.1) 的末项在单位切片上给出
$$
\alpha_m=\mu(m)R_z(m)\mathbf1_{m>u}\mathbf1_{(m,N)=1},
\qquad
\beta_n=R_z(n)\mathbf1_{(n,N)=1}
\sum_{\substack{r\mid n\\r>v}}\Lambda(r).
\tag{4.3}
$$
事实上 $R_z(r)R_z(n/r)=R_z(n)$，而 $(mn,N)=1$ 等价于两个因子都是模 $N$ 的单位。第二系数在 $n\le v$ 时为零，且 $0\le\beta_n\le\sum_{r\mid n}\Lambda(r)=\log n$。原和中 $n<N$，故 $\beta_n\le L$。以下可一开始就在 $n\ge N$ 时将它置零。取任何截断阈值 $L^C$（$C>1$）均无系数尾。

用倍增盒 $(2^ju,2^{j+1}u]\times(2^iv,2^{i+1}v]$ 覆盖长变量，其中 $i,j$ 为非负整数，仅取与真实乘积范围相交的盒。记左端 $M,B_0$，$X=MB_0$。因为盒内 $X<mn\le4X$，相交条件给出
$$
M,B_0\ge N^{1/50}>N^{1/200},\qquad N/(4L^2)\le X\le N.
\tag{4.4}
$$
盒数为 $O(L^2)$。盒尺度可取实数端点，3A 的盒论证所用的是倍增比例及 (4.4)。

**半整数 Perron 分离。** 对 $y>0,\ y\ne1$，在 $\Re s=c>0$ 上积分 $y^s/s$，取高 $T_*$。若 $y>1$，把矩形向左闭合至 $-R$，只穿过留数为 $1$ 的 $s=0$。若 $y<1$，向右闭合至 $R$，无极点。令 $R\to\infty$ 时远侧竖边趋零，因为其长度为 $2T_*$、$|s|\ge R$，且 $y^{\Re s}$ 指数衰减。每条水平边用 $|s|\ge T_*$ 并积分 $y^{\Re s}$，绝对值至多 $y^c/(T_*|\log y|)$。故原积分除以 $2\pi i$ 等于 $\mathbf1_{y>1}+O(y^c/(T_*|\log y|))$。

固定 $\mathcal I\subseteq\mathcal I_N$。将其与盒的整数乘积范围相交，若结果非空，设其最小、最大整数分别为 $A_*,B_*$。取 $b_-=A_*-1/2,\ b_+=B_*+1/2$，使 $b_\pm\in[X-1,4X+1]$。置 $s=L^{-1}+it$，取高 $T_*=N^4$。分别取 $y=b_+/K$ 和 $y=b_-/K$ 并相减，对每个盒内整数 $K=mn$ 有
$$
\mathbf1_{A_*\le K\le B_*}
=\frac1{2\pi i}\int_{L^{-1}-iT_*}^{L^{-1}+iT_*}
 \big((b_+/K)^s-(b_-/K)^s\big)\frac{ds}{s}
 +O(N^{-3}).                                                   \tag{4.5}
$$
确切地说，$|b_\pm-K|\ge1/2$。由 $\log$ 的中值定理，$|\log(b_\pm/K)|\ge |b_\pm-K|/\max(b_\pm,K)\gg 1/N$，且 $b_\pm/K$ 在固定正的上下界之间。所以误差为 $O(N/T_*)$。同时 $ (b_\pm/K)^s=(b_\pm/X)^s(m/M)^{-s}(n/B_0)^{-s}$。外常因子模长有界，积分总绝对质量 $O(\int_{-T_*}^{T_*}|L^{-1}+it|^{-1}dt)=O(L)$，可在 $|t|\le L^{-1}$ 与其余范围分别积分。第一系数变成 $\alpha_m m^{-it}(m/M)^{-1/L}$ 乘单位模常数。实权在盒内单调、无穷范数与变差均 $O(1)$，$|t_0|=|t|\le N^4$。第二系数添上归一化幂，仍为 $O(L)$。所以取 3A 盒内系数指数 $C=2$ 即可。单盒截断误差绝对值至多 $O(X L N^{-3})$，因为盒内有 $O(X)$ 对。乘过下文 $O(L)$ 个模式和 $O(L^2)$ 个盒仍有幂次节省。分离后在原和中保留 $V=N-mn>0$，这个限制在下述标签变量中由 $q_0>0$ 实施。

**标签与 Cauchy–Schwarz。** 固定 §2 的一个 $\phi=\phi^+\phi^-$。记 $\mathcal A$ 为从每个活跃区间取一个素数所成的积，$V_i=\sum_{p\in\mathcal P_i}1/p$，$\mathcal V=\prod_i V_i\asymp_k1$。两因子均为单位，故 $(V,N)=1$ 自动成立。若 $p\in\bigcup_i\mathcal P_i$ 且 $p^2\mid V$，粗的 $m$ 与 $p$ 互素，固定 $m$ 后 $n$ 落在模 $p^2$ 的一类。在盒内 $p^2\le\exp(2L^\beta)\ll B_0$，故有 $O(X/p^2)$ 对。设 $\lambda_1\ge L^\alpha$ 为首个活跃区间的对数左端。所有这类舍弃项的代价至多 $O(XL^{2C}\exp(-L^\alpha))$，因为 $\sum_{p>\exp(\lambda_1)}p^{-2}\ll e^{-\lambda_1}$。

在这些平方之外定义
$$
c(q_0)=\frac{\mu(q_0)\phi^-(q_0)}
{\prod_{i=1}^k (1+\omega_{\mathcal P_i}(q_0))}\qquad(q_0>0),
$$
其中 $\omega_{\mathcal P_i}(q_0)$ 计不同的区间素因子。若 $V$ 漏一个活跃区间，两边皆为零。若全部命中，任一 $a_{\rm lab}\in\mathcal A,\ a_{\rm lab}\mid V$ 都有 $\mu(V)=(-1)^k\mu(V/a_{\rm lab})$，且 $\phi^-(V)=\phi^-(V/a_{\rm lab})$。分母等于可选标签的总数，故
$$
\mu(V)\phi(V)=(-1)^k
\sum_{\substack{a_{\rm lab}\in\mathcal A\\a_{\rm lab}\mid V}}
c(V/a_{\rm lab}).
\tag{4.6}
$$
把先前剔除的平方允许进入右边，每一项分母仍至少为标签数，因为 $1+\omega_{\mathcal P_i}(V/a_{\rm lab})\ge\omega_{\mathcal P_i}(V)$。所以右边在新增点上绝对值至多 $1$，重新允许的代价仍按上述平方预算计算。

取 3A §3 的光滑倍增分解 $\eta_Y$，满足 $\sum_Y\eta_Y(x)=1$，支撑 $Y\le x\le4Y$。例如取光滑单调函数 $\vartheta$ 在 $x\le1$ 为 $1$ 且在 $x\ge2$ 为 $0$，令 $\eta_Y(x)=\vartheta(x/(2Y))-\vartheta(x/Y)$，对 $Y$ 取 $2$ 的整数次幂，直接望远镜即得。标签的大小给 $L^\alpha\ll\log Y\ll_k L^\beta$，故 $O(L)$ 个尺度足够。对固定盒、Perron 相位和 $Y$，写
$$
S_Y(q_0)=\sum_{mn+a_{\rm lab}q_0=N}
 \eta_Y(a_{\rm lab})\widetilde\alpha_m\widetilde\beta_n,\qquad
\mathcal R_Y=\mathcal V^{-2}\sum_{q_0\in\mathbb Z}|S_Y(q_0)|^2,
$$
其中波浪号包含 (4.5) 的系数。实际 $q_0$ 为正，且 $q_0<N/Y$。由 $|c(q_0)|\le1$，Cauchy–Schwarz 给
$$
\left|\sum_{q_0>0}c(q_0)S_Y(q_0)\right|
\le (N/Y)^{1/2}\mathcal V\mathcal R_Y^{1/2}.                      \tag{4.7}
$$

**主弧核验。** 平方展开的两对为 $mn+a_{\rm lab}q_0=N$、$rs+b_{\rm lab}q_0=N$，故行列式为 $b_{\rm lab}mn-a_{\rm lab}rs=N(b_{\rm lab}-a_{\rm lab})$。反过来，当两个标签互素，等式 $b_{\rm lab}(N-mn)=a_{\rm lab}(N-rs)$ 使两边除以标签后得到同一个整数 $q_0=(N-mn)/a_{\rm lab}=(N-rs)/b_{\rm lab}$。共素因子标签对由 3A §6 的绝对误差计数处理，其假设是同样的标签范围和点态对数界。这正是 3A §5.2 的直接方程。活跃素数都避开 $N$，并且大于任何在 (5.2) 中选定的 $B=L^{A_0}$。又有 $z>B$，故 $m,r$ 和标签在主弧展开的小模数上都是单位。模 $N$ 的单位性由 (4.3) 保证。主弧中用到的模数至多 $NB^2$。连续核分离之后的额外第一因子相位高度至多固定对数幂，和 (4.5) 合并后仍为 $N^{O(1)}$。

对于 (5.2) 的非例外特征，3A 用 (4.2) 消去标签素数和。积和在乘积 $j$ 处的系数绝对值至多 $O(L^{2C}\tau(j))$，因为每个 $j$ 至多有 $\tau(j)$ 个分解。平均模数为 $Nq_\parallel\ge N$，每类在 $j\le4X\le4N$ 只有 $O(1)$ 项。用特征正交和逐类 Cauchy–Schwarz，二次矩至多 $O(L^{4C}\sum_{j\le4X}\tau(j)^2)\ll XL^{4C+3}$，即 3A (5.1)。最后一步由 $\tau^2\le\tau_4$ 及固定三个因子、计数第四个因子给出。故非例外部分满足原估计所需的算术条件。

上述除数估计可逐素数幂核对。$(m+1)^2\le\binom{m+3}{3}$，因为 $(m+2)(m+3)-6(m+1)=m(m-1)\ge0$。故乘起来有 $\tau^2\le\tau_4$。同时固定前三个因子并计数第四个因子给 $\sum_{j\le4X}\tau_4(j)\le4X(\sum_{d\le4X}1/d)^3\ll XL^3$。

对例外特征，把盒的 $\mathbf1_{(m,N)=1}$ 与乘上来的特征合并，对最小公倍数模数取同一特征，模数仍 $\le NB^2$。第一因子为
$\mu(m)R_z(m)\chi(m)m^{it_0}$ 乘有界变差实权和常模相位。3A §5.1 的 Perron 移线用
$$
F_\chi(s)=\frac1{L(s,\chi)}\prod_{p\le z}(1-\chi(p)p^{-s})^{-1}.
$$
若 $\chi$ 为主特征，$L(s,\chi)=\zeta(s)\prod_{p\mid q}(1-p^{-s})$ 在 $s=1$ 的极点给 $F_\chi$ 一个零点。有限乘积在 $\Re s>0$ 没有极点，故移线无留数。对非本原特征，3A 将诱导的有限 Euler 因子按 $p\le L^2$ 与 $p>L^2$ 分开估计，对任意模数 $\le N^{O(1)}$ 一致，其中只计不同的素因子。由 §5.1 及 (4.4)，第一系数的任意盒内部分和为 $O_D(ML^{-D})$（任意预定 $D$），因为 $M\ge N^{1/200}$ 使移线因子为 $\exp(-cL^{1-\zeta})$。在 3A (5.2) 的例外项预算中取 $D>\mathscr E+2C+18A_0+2$。故例外部分也符合 (5.2)，从而主弧平方型 $|\mathcal M_Y|\ll_{\mathscr E}XYL^{-\mathscr E}$。

**小弧核验。** 3A §6 的系数条件是点态对数幂界、两因子均支撑在模 $Q$ 的单位以及第一因子的 $z$-粗支撑。(4.3)–(4.5) 给出这些条件，其中 $Q=N$。辅助素数、标签及它们的配置模数均由避开 $N$ 的模式素数构成，位置与标签仍用同一直接行列式。物理端点有非零系数时，第一坐标 $x$ 的所有活跃素数必须已经出现在标签 $c$ 中，因为 $x/c$ 粗，故 3A §6 的唯一标签归约也适用。第二系数的除数和结构不进入根点均匀化、历史算子或谱插值。

全返回步 $I=S=[k]$ 也保留原来的测试。按 3A (6.2) 的相对坐标，原始核令目标补全坐标 $j_1=c'-c$。固定最高返回区间中的旧素数 $\ell$ 与其线，写 $c'=\ell U,\ U=dP_<T_f$。全返回没有新生槽，$T_f=1$ 的抽样质量为 $1$，超过好点第二测试所允许的异常总质量 $e^{-\lambda_{i_*}/4}$，所以这个 $T_f$ 必须通过测试。模 $\ell$ 有 $j_1\equiv-c\ne0$，因为返回素数不在当前标签里。因此目标点随 $j_0$ 变化时落在一条不经原点的仿射直线上，与返回线至多有一个交点；这给 $j_0\equiv j_*\bmod\ell$。位置条件 $j_0+j_1\rho_*\in[1/16,16]$ 随后要求
$$
U\rho_*\bmod1\ \in\ \frac{[1/16,16]+c\rho_*-j_*}{\ell}\bmod1 .
$$
该弧长至多 $16/\ell$。第二测试把不同 $U$ 的距离分开到至少 $100e^{-\lambda_{i_*}}>16/\ell$，所以至多一个 $U$ 符合。由于入标签 $c'/d$ 与 $c$ 互素，可以用 $d=(c,U)$ 恢复共享乘积，继而恢复出、入标签。离开归一化权 $(J+1)^{-k}$ 得以保留。这就是 (6.11) 中的全返回步。

于是 3A (6.11) 给 $|\mathcal R_Y-\mathcal M_Y|\ll_{\mathscr E}XYL^{-\mathscr E}$，与 (5.2) 合并后由 (4.7) 得 $O_k(\sqrt{NX}L^{-\mathscr E/2})$。取 $\mathscr E=2(S+10)$，按 §5 选够大的固定 $k$。$X\le N$，而盒、标签尺度、模式及积分质量的总乘数至多 $O(L^5)$，其中 $\binom{b_{\rm pat}}{3k}\le L$ 对充分大 $N$ 成立。把平方删除和 Perron 误差加回，Type II 对任意整数子区间统一为 $O_S(NL^{-S})$，常数容许依赖 §5 中固定的 $\varepsilon$。

## §5 参数闭环、BV 权和无权素数和

**固定参数及精度。** 置
$$
e=\min(\varepsilon/4,1/10),\qquad
\alpha=\jmath=e/4,\quad \beta=1/2-e,\quad
\varrho=1/2-e/2,\quad \zeta=(1+\beta)/2,\quad \xi=1/10.
$$
由 $0<e\le1/10$，有 $0<\alpha<\beta<\zeta<1$。记
$\gamma=\beta-\alpha=1/2-5e/4$。逐式相减得到
$$
\begin{aligned}
\gamma-(1/2-\varepsilon)&=\varepsilon-\frac54e
 \ \ge\ \frac{11}{16}\varepsilon>0,\\
\varrho-(\beta+\jmath)&=e/4>0,\\
1-(\varrho+\beta+\jmath)&=5e/4>0,\\
1/2+1/25+\xi&=16/25<1.
\end{aligned}                                                   \tag{5.1}
$$
为典型部分选任意固定 $S\ge3$，取 $C=2,\ \mathscr E=2(S+10)$。以下是 3A §7 所需的固定精度顺序
$$
E_0=\mathscr E+4C+10,\quad
G_{\rm step}=E_0+5,\quad
A_0=\lceil G_{\rm step}+\beta+5\rceil,\quad
k=\left\lceil 2(G_{\rm step}+4)/\jmath\right\rceil.
$$
于是 $\jmath k/2>G_{\rm step}+3$、$A_0\ge G_{\rm step}+\beta+4$、$G_{\rm step}>E_0+3$。在历史碰撞估计中取 $c_*=2k+3A_0+10$、$C_0=2(c_*+E_0+5)$。取 $J=\lfloor L^\jmath\rfloor,\ H=\lceil L^\varrho/2\rceil,\ B=L^{A_0}$。两条关于 $\varrho$ 的严格不等式分别保证 3A 的谱插值因子有界和配置网格的对数预算为 $o(L)$。最后为两套筛尾、粗 Möbius 移线及 Fourier 截断取相应固定精度。$b_{\rm pat}$ 以正倍数的 $\log L$ 增长，故 $b_{\rm pat}\ge3k$ 的生效阈值可直接由其 floor 定义给出。针对定理取 $S=3$ 即可。

**整数区间统一估计。** 固定任意整数区间 $\mathcal I\subseteq[1,N-1]$。按 §1 约化后，用 $1=T(V)+E(V)$ 分开。典型项按 §2 的模式分割。§3 的 (3.6) 乘模式数 $O(L)$ 仍是 $O_S(NL^{-S})$，因为先取 $D>S+2$，再用 $16/25<1$ 和 $Z_{\mathrm I}=N^{o(1)}$。§4 的总 Type II 也已给 $O_S(NL^{-S})$。对异常项，因 $0\le\lambda_z\le\Lambda$ 及 $|\mu|\le1$，可在整段 $1\le a<N$ 上使用 §2 的非负估计。由 $b=\lfloor\gamma\log L/\log2\rfloor$，
$$
2^{-b}\le2L^{-\gamma},\qquad b^{3k-1}\ll_k(1+\log L)^{3k-1}.
$$
对任意固定 $\eta>0$ 和非负整数 $r$，$(1+\log L)^r/L^\eta$ 在 $L\ge1$ 上有有效上界。令 $t=\log L$，利用
$\sup_{t\ge0} t^r e^{-\eta t}=(r/(\eta\exp(1)))^r$（$r=0$ 时为 $1$），将 $(1+t)^r$ 展开即可。证书采用的等价预算可由 $(1+t)^2\le2(1+t^2)$ 得到，即 $(1+t)^r\le 2^{r/2}(1+t^2)^{\lceil r/2\rceil}$。取 $\eta=\gamma-(1/2-\varepsilon)>0$，再加上 §1 的各项和 §2 的进程误差，便得
$$
\left|\sum_{a\in\mathcal I}\Lambda(a)\mu(N-a)\right|
\le C_\varepsilon N L^{-1/2+\varepsilon}.
\tag{5.2}
$$
其中 $N^{3/4+o(1)}$ 在有效的大 $N$ 阈值后可界为 $N^{7/8}$，而 $L^j/N^{1/8}$ 对固定 $j$ 有有效上界。

**恢复 BV 权。** 令 $A(t)=\sum_{1\le a\le t}\Lambda(a)\mu(N-a)$（整数 $1\le t<N$），并令 $A(0)=0$。把 $\Lambda(a)\mu(N-a)$ 写为 $A(a)-A(a-1)$ 并移项，得到
$$
S_N(w)= A(N-1)w((N-1)/N)
       +\sum_{a=1}^{N-2}A(a)\bigl(w(a/N)-w((a+1)/N)\bigr).
$$
由 (5.2) 取绝对值，右侧至多
$\sup_t|A(t)|(\|w\|_\infty+\operatorname{Var}(w))$。这一步也适用于在有跳点处任意取值的 BV 函数，只需用该函数的点态总变差。

**去掉 $\log p$。** 由 3A (4.2) 取模 $1$，以 $x$ 为变量并在其证明中取 $N=\max(3,\lceil x\rceil)$，得到 $\sum_{n\le x}\Lambda(n)=x+O(x^{3/4}\log^{O(1)}(2x))$。底数至多 $\sqrt x$、指数至多 $\log x/\log2$ 的高次素数幂总权 $\ll \sqrt x\log^2(2x)$。故
$\vartheta(x):=\sum_{p\le x}\log p=x+O(x^{3/4}\log^{O(1)}(2x))$，特别地对充分大的 $x$，$\vartheta(x)\ge x/2$。对 $t\ge4$，
$\pi(t)\le \sqrt t+2\vartheta(t)/\log t\ll t/\log t$，因为 $p>\sqrt t$ 时 $\log p\ge(\log t)/2$。同理 $\pi(N)\ge\vartheta(N)/L\ge N/(2L)$ 对充分大的 $N$ 成立。

逐素数写 $\log(N/p)=\int_p^N dt/t$ 并交换有限和与积分，得到
$$
\sum_{p<N}\log(N/p)=\int_2^N\frac{\pi(t)}{t}\,dt
\ll \sqrt N+N/L\ll N/L.
$$
这里在 $[2,\sqrt N]$ 用 $\pi(t)\le t$，在 $[\sqrt N,N]$ 用 $\log t\ge L/2$ 和刚证明的上界。若 $p=N$，积分端点的计数差不影响等式。记 $P_N=\sum_{p<N}\mu(N-p)$。由于 $|\mu|\le1$，先去高次素数幂再把 $\log p$ 换为 $L$，即有
$$
|S_N(1)-LP_N|\ \ll\ \sqrt N L^2+N/L\ \ll\ N/L.                  \tag{5.3}
$$
最后一项用 $L^3 e^{-L/2}$ 的有效有界性。由 (5.2) 和 (5.3)，
$$
|P_N|\ll_\varepsilon (N/L)L^{-1/2+\varepsilon}
\ll_\varepsilon \pi(N)L^{-1/2+\varepsilon}.
$$
反向由 (5.3) 和 $\pi(N)\ll N/L$ 也给同精度的无权 $\Lambda$ 界。

**效性与有限范围。** 上述阈值只取决于固定精度和 (5.1) 的正间隙。两层筛的阶数有 (3.5) 和 §2 的阶乘界。诸如 $L^A e^{-cL^\eta}$、$L^A N^{-c}$ 的吸收可由微分求最大值并在最大值点之后用单调性找阈值。3A 使用的解析输入在 GRH 给定后同样有效，其估计来自有限 Euler 因子、显式 Perron 截断和带幂次误差的配置计数。配置预算中的固定素因子函数可用有效的 $\tau_j(n)\ll_{j,\delta}n^\delta$、$4^{\omega(n)}\ll_\delta n^\delta$ 计费。在素数幂上 $\tau_j(p^m)=\binom{m+j-1}{j-1}\le j^m$，因为可将 $m$ 个带序号的副本各分给 $j$ 个位置之一。对于 $p^\delta\ge\max(j,4)$ 的素数，两种局部因子均已被 $p^{\delta m}$ 控制。对剩余有限素数，用关于 $m$ 的多项式除以 $p^{\delta m}$ 的有效上界逐一计费。因而不涉及任何不可有效零点阈值。若 $N_0(\varepsilon)$ 是合并后阈值，则 $3\le N<N_0$ 用 $|S_N(w)|\le \|w\|_\infty NL$ 及 $|P_N|\le \pi(N)$，分别将常数增大 $(\log N_0)^{3/2-\varepsilon}$ 和 $(\log N_0)^{1/2-\varepsilon}$ 即可。这样两条界都对全体 $N\ge3$ 一致，并且常数仅依赖于 $\varepsilon$。

## §6 奇偶符号与本路线的精确指数限制

在平方自由的 $V=N-a$ 上，$\mu(V)=(-1)^{\omega(V)}$。只知道非负的进程密度和无命中次数，无法从本节的筛推出这两个符号均衡。§2 的筛用于控制异常项的质量，典型项的符号消去由 §3 的 Möbius 进程界与 §4 的反射 Type II 估计给出。

令 $Z(V)$ 指示 $V$ 在全部 $b$ 个模式区间都未命中，记 $\Delta_N=\prod_{j\le b}\prod_{p\in\mathcal P_j^0}(1-1/(p-1))$。由 (2.1)，取其中 $D=2$，有

$$
\Delta_N=2^{-b}\bigl(1+O(b L^{-2})\bigr)\asymp 2^{-b}.
\tag{6.1}
$$

要在零命中子集中保留 $\mu^2(V)$，再禁止所有素数 $\ell\le R=L^4$、$\ell\nmid N$ 的事件 $a\equiv N\pmod{\ell^2}$。有效地取 $N$ 足够大，便有 $L^4<e^{L^\alpha}$ 且 $8\log L\le L^\beta$。于是新模数 $\ell^2$ 与模式素数互素，新模数之间也互素，且每个模数的对数仍至多 $L^\beta$。新事件仍是约化类，局部坏概率为 $1/\varphi(\ell^2)=1/[\ell(\ell-1)]$。其总和至多 $\sum_{n=2}^{\infty}1/[n(n-1)]=1$，末一等式由望远镜求和得到。这保证加入平方条件后 $S_0\ll\log L$。每个新概率 $t$ 也满足 $0<t\le1/2$，由 $-\log(1-t)\le2t$ 得

$$
\Pi_N:=\prod_{\substack{\ell\le L^4\\\ell\ \text{素},\ \ell\nmid N}}
\left(1-\frac1{\ell(\ell-1)}\right)\ge \exp(-2).
\tag{6.2}
$$

现用 §2.2 的两种截断，取偶阶 $r$ 上界、相邻奇阶 $r+1$ 下界。新旧坏事件的联合计数仍由 (2.2) 给出。两边的共同主项是 $N\Delta_N\Pi_N$，因此

$$
\sum_{1\le a<N}\Lambda(a)Z(N-a)
 \prod_{\substack{\ell\le L^4\\\ell\ \text{素},\ \ell\nmid N}}
    \mathbf1_{\ell^2\nmid N-a}
=N\Delta_N\Pi_N+O(NL^{-3}+N^{3/4+o(1)}).
\tag{6.3}
$$

再去掉非单位 $a$，只损失 §1 的 $O(L^2)$。在单位切片，$\ell\mid N$ 时 $\ell\nmid N-a$，故所有 $\ell\le R$ 的素数平方现在都已排除。若某个素数平方 $\ell^2\mid N-a$ 且 $\ell>R$，则 $\ell\le\sqrt N$，相应的 $a$ 至多 $N/\ell^2+1$ 个。用 $\Lambda(a)\le L$ 后，总损失至多

$$
L\sum_{R<\ell\le\sqrt N}\left(\frac N{\ell^2}+1\right)
\ll L\left(\frac N{R}+\sqrt N\right)=O(NL^{-3}+\sqrt N\,L),
$$

其中可将素数求和放宽到所有整数。于是，由 (6.1)–(6.3) 和 $2^{-b}\asymp L^{-(\beta-\alpha)}$，有

$$
\sum_{\substack{1\le a<N\\(a,N)=1}}\Lambda(a)Z(N-a)\mu^2(N-a)
\gg N2^{-b}
\tag{6.4}
$$

对全体充分大的 $N$ 一致。反向上界可去掉 $\mu^2$，仅对模式素数用 §2.2 且不设豁免，得到 $O(N2^{-b})$。§1 的裁边和粗化合计只损失 $O(N/L)+O_D(NL^{-D})=o(N2^{-b})$，所以 (6.4) 也成立于本稿实际保留的样本。由于 $k\ge1$，这是 $E(V)=1$ 的子集，且 $|\mu(V)|=\mu^2(V)$。

本地 (6.5) 的路径配置预算要求 $\varrho+\beta+\jmath<1$，(6.10) 之后的谱插值预算要求 $\beta+\jmath<\varrho$。相加给 $\beta+\jmath<1/2$。在这些约束下，固定模式范围的异常部分即使乘 $|\mu(V)|$，仍有至少 $N L^{-(\beta-\alpha)}$ 的绝对质量。因此单靠改紧异常集的无符号上界，无法在现有分区上取得 $NL^{-1/2}$。本路线可以让固定参数下的节省指数任意接近 $1/2$。达到精确端点或更深的节省，需要在异常项中利用符号消去，或扩大引擎可处理的模式素数范围。式 (6.4) 衡量的是绝对质量。
