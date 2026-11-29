# Dirichlet GRH 下的尖锐方盒与粗糙反射奇偶

**摘要**　在 Dirichlet GRH 下，我们控制尖锐 Möbius 方盒的 Fourier 范数，并给出相应的固定幂短窗例外集。对一个短素数、一个长素数和一个粗糙整数的三元反射和，我们证明 Möbius 与 Liouville 符号在广泛的次幂粗糙尺度上具有任意对数幂节省，在固定幂粗糙尺度上呈现带三元奇异级数的 Dickman 主项。对二元素数反射，每个满足 \(H/(\log X)^6\to\infty\) 的短窗内，几乎所有偶数都具有相应的固定幂粗糙奇偶渐近。最后给出区间与余类联合约束下的反射估计和共享商行列式的标签对角化条件。

引入短素数第三变量后，长素数的有理弧局部均方使粗糙变量可以在窄弧上展开。次幂尺度由筛截断或趋零的 Dickman 系数控制，固定幂尺度由主特征给出负主项。二元问题沿用粗糙变量的特征分解，素数侧的局部均方在 Farey 单元之间传递为短窗例外集估计。

## 1. 记号、定理及解析输入

设 \(e(t)=\exp(2\pi it)\)，\(\mathbb T=\mathbb R/\mathbb Z\) 取总质量为一的 Haar 测度，\(\widehat f(\alpha)=\sum_n f(n)e(\alpha n)\)。加法卷积在 \(\mathbb Z\) 上定义。实区间均取与整数集的交，允许开、闭或半开端点。算术函数的正整数定义包括 \(\mu(1)=\lambda(1)=1\)，在非正整数处延拓为零。写 \(R_y(n)=\mathbf1_{P^-(n)>y}\)，\(P^-(1)=\infty\)。\(w\) 的范数是点态上确界与总变差之和。全文 \(\ll\) 在有限起始范围内由放大常数实现。依赖列于下标。以下 GRH 包括模 \(1\) 的 RH。

记 \(c_q(N)=\sum_{(h,q)=1}e(hN/q)\) 为 Ramanujan 和（求和遍历模 \(q\) 的余类），并记
\[
\mathfrak S_k(N)=\sum_{q\ge1}\frac{\mu(q)^k}{\varphi(q)^k}\,c_q(N)
=\prod_{p}\left(1+\frac{(-1)^k c_p(N)}{(p-1)^k}\right),
\qquad k=2,3.
\]
这里 \(c_p(N)=p-1\) 若 \(p\mid N\)，否则 \(c_p(N)=-1\)。对每个 \(N\ge1\)，两个级数均绝对收敛。素数 \(2\) 的局部因子给出 \(\mathfrak S_2(N)=0\)（\(N\) 奇）和 \(\mathfrak S_3(N)=0\)（\(N\) 偶）。在相应的可容许奇偶类上，两者均有绝对正常数下界。Dickman 函数 \(\rho_{\rm D}\) 在 \([0,1]\) 上为 \(1\)，在 \(u>1\) 满足 \(u\rho_{\rm D}'(u)=-\rho_{\rm D}(u-1)\)，在负半轴延拓为零。

**定理 1（尖锐方盒及短窗）。** 设 \(X\ge3\)，\(1\le U,A\le X,\ UA=X\)，\(I_U\subseteq[U,2U]\)，\(I_A\subseteq[A,2A]\)。设
\[
F_U(n)=\sum_{ua=n}\mathbf1_{I_U}(u)\mathbf1_{I_A}(a)\mu(a)\log a.
\]
在 GRH 下，\(\|\widehat F_U\|_\infty\ll_\varepsilon X^\varepsilon\min\{A+U\sqrt A,\ U\sqrt A+X^{3/4}\}\)。写 \(U=X^\gamma\)，则指数为
\[
b(\gamma)=\max\{(1+\gamma)/2,\ \min(1-\gamma,3/4)\}.
\]
对每个固定 \(0<\gamma<1\)，任何一致上界 \(O(X^{(1+\gamma)/2-\delta})\)、\(\delta>0\)，都与 RH 矛盾。在 \(1/3\le\gamma\le 1\) 时，此结论排除对所证指数的固定幂次改进（端点 \(\gamma=1\) 的直接下界见 §2.3）。

若 \(\sum|G_1(n)|^2\ll_\varepsilon X^{1+\varepsilon}\)，则 \(\sum_{N'}|(F_U*_{\rm add}G_1)(N')|^2\ll_\varepsilon X^{1+2b(\gamma)+\varepsilon}\)，常数另依赖 \(G_1\) 的范数界。令
\[
\ell(\gamma)=2b(\gamma)-1=\max\{\gamma,\min(1-2\gamma,1/2)\}.
\]
若 \(d=\lambda_{\rm win}-\ell(\gamma)>0\)，任何长度 \(X^{\lambda_{\rm win}}\) 的窗中，\(|F_U*_{\rm add}G_1|>X^{1-d/8}\) 的整数至多 \(O_{d,K_{G_1}(d/8)}(X^{\lambda_{\rm win}-d/2})\)，其中 \(K_{G_1}(\varepsilon)\) 是 \(\sum_n |G_1(n)|^2\le K_{G_1}(\varepsilon)X^{1+\varepsilon}\) 中的常数。在 \(\gamma=1/3\) 可取 \(\lambda_{\rm win}=1/3+\eta\)。在 \(1\le U\le X^{5/11}\) 可一致取 \(\lambda_{\rm win}=1/2+\eta\)，\(\eta>0\)。\(\Lambda\) 及其截断在这里均理解为限制到长度 \(O(X)\) 的正整数范围。

**定理 2（三元粗糙反射奇偶，P1）。** 假设 Dirichlet GRH。对于 \(f\in\{\mu,\lambda\}\)，定义
\[
T_f(N;P,y)=\sum_{\substack{p_1+p_2+a=N\\p_1\le P,\ a\ge1}}R_y(a)f(a),
\qquad 2\le P\le N,\quad L=\log N.
\]

**(a) 次幂粗糙尺度。** 对任意 \(A>0\)，可先选定 \(C=C(A)\)。对任意固定 \(0<\alpha<1\) 或 \(c>0\)，分别取 \(1\le y\le\exp(L^\alpha)\) 或 \(1\le y\le N^{c/\log L}\)。在 \(L^C\le P\le N\) 时
\[
T_f(N;P,y)\ll_{A,\alpha,c} \pi(P)\pi(N)L^{-A}
\]
对 \(N\) 的两种奇偶性一致。特别适用于 \(P=\exp(L^\beta)\)、固定 \(0<\beta<1\)，以及 \(P=N^\theta\)、固定 \(0<\theta<1\)。只要求相对抵消时，有绝对常数 \(C_1\)，对 \(L^{C_1}\le P\le N\) 和任意 \(1<y=N^{o(1)}\) 有 \(T_f=o(\pi(P)\pi(N)/\log y)\)。对 \(1<y\le N\)，设 \(u=L/\log y\)，则 Dickman 因子小于任意对数幂当且仅当 \(u\log u/\log L\to\infty\)。对 \(u\to\infty,\ u\log u=O(\log L)\) 的过渡带，若 \(P\) 随 \(N\) 最终满足每个所需的多对数长度下界，则奇数 \(N\) 的实际主项保留 \(\rho_{\rm D}(u-1)\)，见第 4 节。

**(b) 固定幂粗糙尺度。** 对任意固定 \(0<\delta<1\)，当 \(L^{C_0}\le P\le N\) 且 \(C_0\) 为足够大的绝对常数时，
\[
T_f(N;P,N^\delta)
=-\rho_{\rm D}(1/\delta-1)\,\mathfrak S_3(N)
\frac{\sum_{p\le P}(N-p)}{L^2}
+o_\delta\!\left(\frac{\pi(P)N}{L^2}\right).
\]
特别地，若 \(P=o(N)\)，式中的 \(\sum_{p\le P}(N-p)\) 可替换为 \(\pi(P)N\)。奇数 \(N\) 的系数严格为负，偶数 \(N\) 有 \(\mathfrak S_3(N)=0\)。若 \(1/2\le\delta<1\)，则 \(\rho_{\rm D}(1/\delta-1)=1\)，粗糙变量 \(a>1\) 必为素数。

在无粗糙约束的 \(y=1,\ P=N^\theta,\ 0<\theta<1\) 情形，另有显式幂次节省
\[
T_f(N;P,1)\ll_{\theta}\pi(P)\pi(N)N^{-\theta/32}.
\]

**定理 3（每个短窗内的固定幂粗糙奇偶渐近，P2）。** 假设 Dirichlet GRH。令 \(L_X=\log X\)，取固定 \(0<\delta<1/2\) 和 \(f\in\{\mu,\lambda\}\)，定义
\[
P_f(N,y)=\sum_{p<N}R_y(N-p)f(N-p).
\]
对每族满足 \(1\le H\le X\)、\(H/L_X^6\to\infty\) 的窗 \([X,X+H]\)，除 \(o_\delta(H)\) 个偶数 \(N\) 外，一致有
\[
P_f(N,N^\delta)
=-\rho_{\rm D}(1/\delta-1)\,\mathfrak S_2(N)\frac{N}{(\log N)^2}
+o_\delta\!\left(\frac{X}{L_X^2}\right).
\]

**定理 4（区间和余类的联合局部化）。** 在 GRH 下，设 \(L=\log N\)，\(N\ge3\)，\(I\subseteq[1,N]\) 长度 \(H>0\)，\(r\ge1\) 为整数且 \(Nr/H\le L^B\)，\(a\bmod r\) 任意。令 \(J=I\cap[1,N)\)。对点态 BV 权 \(w\)（例如 \(w(n/N)\) 或 \(w((n-\inf I)/H)\)），以下用 \(V_w\) 指所取离散权在 \(J\) 上的上确界加变差。定义
\[
D_{N,r,a}(y)=
\mathbf1_{\forall p\mid r,\ p\le y:\ p\nmid N-a}
\prod_{\substack{p\le y\\p\nmid Nr}}\left(1-\frac1{p-1}\right).
\]
取 \(y=1,\ \kappa=1/2\)，或者 \(y=\exp(L^{\alpha_0}),\ 0<\alpha_0<1/2,\ \kappa=1/2-\alpha_0\)。若 \((a,r)=1\)，对 \(f=\mu,\lambda,\ 0<\varepsilon<\kappa\) 和任意固定 \(S>0\)，
\[
\left|\sum_{\substack{n\in J\\n\equiv a\ (r)}}\Lambda(n) f(N-n)R_y(N-n)w(n)\right|
\ll_{B,\alpha_0,\varepsilon,S} V_w
\left(\frac H{\varphi(r)}D_{N,r,a}(y)L^{-\kappa+\varepsilon}+HL^{-S}\right).
\tag{L.1}
\]
对素数和（以 \(\mathbf1_{\mathbb P}(n)\) 代替 \(\Lambda(n)\)），右边除以 \(L\)。若 \((a,r)>1\)，素数和的绝对值至多 \(V_w\)，\(\Lambda\) 版本至多 \(V_w L\)。若该 gcd 有两个不同素因子，二者均为零。若单位类的 \(D_{N,r,a}(y)=0\)，则粗糙和只可能来自底素数 \(2\) 的幂，或恒为零，详见证明。取 \(y>1\) 时统一有 \(D_{N,r,a}(y)\ll_B (1+\log L)/\log y\)，故也有相对尺度 \(H/(\varphi(r)L\log y)\) 的任意 \(\kappa\) 以下的对数幂节省。

同一 \(I,r,a\) 下对任意 \(\varepsilon>0\)，包括所有非单位类，
\[
\left|\sum_{\substack{n\in J\\n\equiv a\ (r)}}\mu(n)\mu(N-n)w(n)\right|
\ll_{B,\varepsilon}V_w\,\frac Hr\,L^{-1+\varepsilon}.
\tag{L.2}
\]
若 \((N,a,r)\) 被某个素数平方整除，和恒为零。这里的二元 Chowla 指 Möbius–Möbius。

**定理 5（直接行列式的标签对角化）。** 设 \(q_0>0\) 为整数，\(A_1,A_2\in[Y,4Y]\cap\mathbb Z\)，且 \(x_i+A_i q_0=N\)。若 \(x_1,x_2\) 同在长度 \(H\) 的区间和同一模 \(r_0\ge1\) 的余类中，设
\[
r_{\rm eff}=r_0/(r_0,q_0),\qquad M=\min(3Y,H/q_0).
\]
则 \(A_1-A_2\in r_{\rm eff}\mathbb Z\)、\(|A_1-A_2|\le M\)。当 \(M<r_{\rm eff}\) 时，两标签和两乘积均相等。区间单独作用时的充分条件为 \(H<q_0\)，等差单独作用时为 \(r_{\rm eff}>3Y\)。在裁剪特例中，设 \(N>1\)、\(L=\log N\)、\(Y>0\) 且 \(T\) 固定。若反射端截去 \(N-x<N/L^T\)，则 \(4HYL^T/N<1\) 足够。特别地，固定 \(H=N^{\theta_0},\ \theta_0<1\)，\(Y=N^{o(1)}\) 的组合在充分大的 \(N\) 处满足该条件。结论为确定性的原始平方支撑命题，无需 GRH。

**Paper 4 依赖。** 以下用本地 `paper/QuantitativeReflectedChowla_RoughPrimeParity.tex`（Paper 4）的 Lemmas `inverse`、`prime-characters`、`rough-shift`，截断 Perron 式 `perron`，以及 Proposition `history` 的行列式二次型。底本为 `route-ghi` 的 `76ab47b`。本文复核了「审查短窗口均方构想」的构想 #8、「评估 Paper 4 前沿目标可行性」的 4C 和「评估算术级数与短区间可行性」的 2A–2C。第 6 节逐一论证该命题在本稿中用到的两项参数扩展。其余新引理在下文证明。谱历史算子输入的适用范围保持在 Paper 4 的 GRH 假设内。

### 引理 1.1（任意余类、虚移与锐端点）

固定 \(K>0\)。对 \(q,|t|+3\le Z^K,\ Z\ge3,\ 1\le M\le 2Z\)，有
\[
\sup_{x\le 2M}\Big|\sum_{n\le x} f(n)\chi(n)n^{it}\Big|
\ll_{\epsilon,K} M^{1/2} Z^\epsilon,\quad f=\mu,\lambda.
\tag{1.1}
\]
同一界适用于任意一条 \(n\equiv c\bmod q\) 的区间和及范数有界的 BV 权，\(\log n\) 权只多一固定对数因子。对模 \(m\le N^K\) 的单位类 \(c\)，另有
\[
\sum_{\substack{n\in J\\n\equiv c\ (m)}}\Lambda(n)
=\frac{|J|}{\varphi(m)}+O_K(N^{3/4}L^{C_K}),
\tag{1.2}
\]
其中 \(J\subseteq[1,N]\) 为实区间，\(|J|\) 为长度，\(C_K\) 固定。

**证明。** 特征 Dirichlet 级数为 \(1/L(s,\chi)\) 和 \(L(2s,\chi^2)/L(s,\chi)\)，后者分子在 \(\Re s\ge1/2+\eta\) 至多 \(\zeta(1+2\eta)\)。这些表达式在该区域全纯，主特征的极点在分母给出零。对虚移在级数中置换 \(s\mapsto s-it\)。取保留整数集合的半整数端点 \(x'\)，Perron 高度 \(Z^6\)，起始线 \(1+1/\log(2x')\)，移动至 \(1/2+\eta\)。Paper 4 的逆 \(L\) 界（用 \(\max(K,8)+2\) 控制高度及模数）给出竖边 \(O((x')^{1/2+\eta}Z^\nu\log Z)\)、两横边 \(O(x'Z^{\nu-6})\)，截断误差 \(O(x'\log(2x')Z^{-6})\)。起始线超过 \(2\) 的有限小端点可直接求和。否则整个矩形受所引逆界控制，取 \(\eta,\nu<\epsilon/8\) 即可。

若 \(d=(c,q)\)，写 \(n=dv\)，令 \(v\equiv c/d\bmod q/d\)，后者是单位类。对 \(\mu\)，非平方自由 \(d\) 给零，否则用 \(\mu(dv)=\mu(d)\mu(v)\mathbf1_{(v,d)=1}\)。对 \(\lambda\)，直接用完全乘法性。单位类的正交平均的系数绝对质量为 \(1\)，在 \(\mu\) 情形乘以模 \(d\) 的主特征，乘积模数至多 \(q\)。模 \(1\) 用单元素单位群。故 (1.1) 亦给该类界。取前缀差并作离散 Abel 求和。最后对素数幂用 Paper 4 的 `prime-characters` 和单位类特征正交，两个端点主项之差为区间长度，舍入至多 \(O(1)\)。∎

## 2. 定理 1 的证明

### 2.1 几何和与单位、非单位类

记 \(G(v)=\sum_{u\in I_U}e(uv)\)，\(a\) 处的内和就是 \(G(\alpha a)\)。若 \(I_U\) 无整数，结论立即成立。否则几何级数公式给出
\[
|G(v)|\ll\min(U,\|v\|^{-1}),\qquad
|G'(v)|\ll\min(U^2,U/\|v\|+\|v\|^{-2}),
\tag{2.1}
\]
其中 \(\|v\|\) 为到最近整数的距离，\(1/0=\infty\)。导数的第二界来自微分 \(e(mv)(1-e(kv))/(1-e(v))\)，\(m\) 为首项、\(k\) 为项数，二者 \(O(U)\)。在 \(\|v\|\le1/U\) 用第一界，其余积分第二界，得 \(\int_\mathbb T |G'|\ll U\log(2U)\)。

Dirichlet 逼近取 \(Q=\lceil A\rceil\)，\(\alpha=h/q+\beta\)，\((h,q)=1,\ q\le Q,\ |\beta|\le1/(qQ)\)。在任一至多 \(q\) 个连续整数的块内，有理部分是平移后的互异 \(1/q\) 网格点，相对线性漂移至多 \(1/q\)。故每个长度 \(1/q\) 的圆周小格至多容纳绝对常数个点。按离零的格距和谐级数求和，块上的 \(\sum_a\min(U,\|\alpha a\|^{-1})\ll U+q\log(2q)\)。若 \(q>U\)，全部块 \(O(1+A/q)\)，总计 \(\ll A\log(2X)\)，并允许 \(\log a\) 权。

若 \(q\le U\)，按 \(a\bmod q\) 拆分。对每个余类，引理 1.1（含非单位类）给 \(\mu(a)\log a\) 的全部区间前缀界 \(\ll_\epsilon \sqrt A X^\epsilon\)。在包含 \(I_A\) 的端点 \(t_-,t_+\) 上，Abel 权 \(G(hj/q+\beta t)\) 的首值求和 \(\ll U+q\log(2q)\)，由平移网格估计。变差求和至多 \(\int_{\mathbb T}|G'|\)，因为从 \(hj/q+\beta t_-\) 到 \(hj/q+\beta t_+\) 的弧长不超过 \(1/q\)，各弧内部互不交叠。\(\beta=0\) 时变差为零。因此这一支为 \(\ll_\epsilon U\sqrt A X^\epsilon\)。吸收对数得到指数 \(b_0(\gamma)=\max(1-\gamma,(1+\gamma)/2)\)。

### 2.2 特征 Parseval、加权 Mellin 反演与移高 Perron

独立地取 Dirichlet 逼近尺度 \(Q=\lfloor\sqrt X\rfloor\)，于是 \(q\le\sqrt X,\ B_1=|\beta|X\ll\sqrt X/q\)。选一个固定 \(\eta_1\in C_c^\infty((1/2,5))\)，在 \([1,4]\) 上等于 \(1\)，写 \(\Phi(v)=\eta_1(e^v)e(\beta X e^v)\)，以及
\[
W(t)=(2\pi)^{-1}\int_{\mathbb R}\Phi(v)e^{-itv}\,dv,\qquad
e(\beta ua)=\int W(t)(u/U)^{it}(a/A)^{it}\,dt.
\]
最后等式在锐盒上逐项成立。Plancherel 给 \(\|W\|_2\ll1\)。对任意固定 \(0<\omega<1/4\) 置 \(T=(1+B_1)X^\omega\)，重复分部积分 \(j\) 次得 \(|W(t)|\ll_j(1+B_1)^j|t|^{-j}\)。故取 \(j>1+12/\omega\) 后 \(\int_{|t|>T}|W(t)|\,dt\ll_\omega X^{-10}\)。尾积分贡献 \(\ll X^{-9}\log(2X)\)，且 \(qT\ll X^{1/2+\omega}\)。

拆 \(d=(a,q)\)，\(a=db\)，\(q'=q/d\)，仅平方自由 \(d\) 有贡献，\(b\) 为 \(q'\)-单位，\(\mu(db)=\mu(d)\mu(b)\mathbf1_{(b,d)=1}\)。置
\[
G_j(t)=\sum_{u\in I_U}(u/U)^{it}e(huj/q'),\qquad j\bmod q'.
\]
展开 \(G_j(t)\) 在单位群上的特征 Fourier 分解。若 \(C_\chi=\varphi(q')^{-1}\sum_j^*G_j(t)\overline{\chi(j)}\)，则
\(\sum_\chi|C_\chi|\le(\sum_j^*|G_j(t)|^2)^{1/2}\)，由特征 Parseval 与 Cauchy–Schwarz。对应 \(b\) 侧系数是
\[
\mu(d)\sum_{db\in I_A}\mu(b)\mathbf1_{(b,d)=1}\chi(b)\log(db)
\bigl(b/(A/d)\bigr)^{it}.
\]
模数至多 \(q\)，\(|t|\le T\ll X^2\)。由把 Perron 轮廓移至 \(1/2+\eta\) 的 (1.1) 及 Abel，上式 \(\ll_\epsilon \sqrt{A/d}\, X^\epsilon\)。若 \(1/2\le A/d<1\) 直接估计有限项，若 \(A/d<1/2\) 这一支为空。域中 \(q'=1\) 的展开仍成立。

对所有 \(j\bmod q'\) 的加法正交给出
\[
\int_{-T}^{T}\sum_{j\bmod q'}|G_j(t)|^2dt
\ll q'UT+U^2\log(2U).
\tag{2.2}
\]
对角给 \(2Tq'\# I_U\)。非对角要求 \(q'\mid u-v\)，每对的积分绝对值至多 \(2/|\log(u/v)|\ll U/|u-v|\)，且每个非零差 \(q'k\) 至多 \(O(U)\) 对，故得第二项。对 \(W\) 和 (2.2) 用积分 Cauchy–Schwarz，单个 \(d\) 的界为
\[
\ll_\epsilon X^\epsilon \sqrt{A/d}\,
(\sqrt{q'UT}+U\sqrt{\log(2U)}).
\]
求和用 \(\tau(q)\ll_\epsilon X^\epsilon\)，\(q'\le q\)，\(UA=X\)，得 \(U\sqrt A+X^{3/4}\) 乘 \(X^\epsilon\)，其中先取 \(\omega\) 与各中间损失小于最终允许的 \(\epsilon\)。两项 Fourier 界取小，给定理 1。特别地 \(b(1/3)=2/3\)。逐 \(u\) 使用 Baker–Harman 的 \(A^{3/4+\epsilon}\) 并对 \(\log a\) 作 Abel，只给 \(X^{5/6+\epsilon}\)。[Baker–Harman，1991](https://doi.org/10.1112/jlms/s2-43.2.193)

### 2.3 最优性和例外集

若存在固定 \(\delta>0\) 使指数 \((1+\gamma)/2-\delta\) 一致成立（\(0<\gamma<1\)），不妨减小到 \(0<\delta<(1-\gamma)/4\)。取 \(\alpha=0,\ I_U=[U,2U],\ I_A=(A,2A]\)，\(\#I_U\gg U\)，得 \(\sum_{A<a\le2A}\mu(a)\log a=O(A^{1/2-\delta/(1-\gamma)})\) 对全部实 \(A\ge2\) 成立。若假定改进写成 \(+\epsilon\)，先取 \(\epsilon<\delta/2\)。二进相加得全部加权前缀同界。对 \(1/\log a\) 作 Abel 并加上 \(a=1\)，得 \(M(t)=O(t^{1/2-\delta/(1-\gamma)})\)。于是 \(s\int_1^\infty M(t)t^{-1-s}\,dt\) 在 \(\Re s>1/2-\delta/(1-\gamma)\) 全纯，且在 \(\Re s>1\) 等于 \(1/\zeta(s)\)。与 \(\zeta(s)\) 相乘后由恒等定理延拓到一个非平凡临界线零点附近，在零点将给 \(0=1\)。这里仅用经典的非平凡零点存在性和 RH。在端点 \(\gamma=1\)（此时 \(U=X,\ A=1\)），取 \(I_U=[X,2X],\ I_A=(1,2]\) 并在 \(\alpha=0\) 处求值，因 \(a=2\) 给出 \(\mu(2)\log 2=-\log 2\)，直接有 \(|\widehat F_U(0)|=(\log 2)\#I_U\gg X\)，同样无条件排除任何固定幂次改进。

Plancherel 给 \(\|F_U*_{\rm add}G_1\|_2^2\le\|\widehat F_U\|_\infty^2\|G_1\|_2^2\)。对 \(G_1\in\ell^2(\mathbb Z)\) 由有限支撑截断收敛得到一般情形。方盒系数 \(\le \tau(n)\log(2n)\)，支撑 \(n\le4X\)，故平方范数 \(\ll X\log^5(2X)\)，因为 \(\tau^2\le\tau_4\) 且 \(\sum_{n\le V}\tau_4(n)\le V(1+\log V)^3\)。普通 \(\Lambda\) 及按输入大小截断的版本逐项至多 \(\log(2n)\)。若 \(\Lambda_{\le Y}(n)=-\sum_{d\mid n,\ d\le Y}\mu(d)\log d\) 表示按除数截断，则用 \(\tau(n)\log(2n)\) 界，同样得到所需范数。在 Fourier 界中取 \(\varepsilon=d/16\)，在 \(G_1\) 的平方范数中取 \(\varepsilon=d/8\)，故均方损失为 \(d/4\)。用 Markov 及阈值 \(X^{1-d/8}\)，得到全局 \(O_{d,K_{G_1}(d/8)}(X^{\ell(\gamma)+d/2})\) 的坏点数，故每个所述短窗满足结论。公式展开为
\[
(b,\ell)=
\begin{cases}
(3/4,1/2),&0\le\gamma\le1/4,\\
(1-\gamma,1-2\gamma),&1/4\le\gamma\le1/3,\\
((1+\gamma)/2,\gamma),&1/3\le\gamma\le1 .
\end{cases}
\]
全带估计可用固定余量 \(\eta\) 选择范数指数 \(\eta/8\)，常数只依赖 \(\eta\) 和 \(K_{G_1}(\eta/8)\)，甚至覆盖 \(U\le X^{1/2}\)。这里的顺序为对每个 \(U,I_U,I_A,G_1\) 有相同坏点数界，坏点集合可以随数据变化。对指定的至多 \((\log X)^C\) 个数据组，也可先保留一半固定余量再合并坏点。

若要求一个坏点集同时适用于所有满足范数条件的 \(G_1\)，则任一指定目标整数 \(N_0'\) 都可成为坏点。取 \(\gamma=1/3\) 和完整盒，两个边区间中的素数 \(p,a\) 给出互异的 \(pa\)，在盒中各只有一个因子分解，系数为 \(-\log a\)。由素数定理 \(\|F_U\|_2^2\gg X\)。令 \(G_1(k)=\sqrt X\,\overline{F_U(N_0'-k)}/\|F_U\|_2\)，则 \(\|G_1\|_2^2=X\)，而在 \(N_0'\) 的卷积值为 \(\sqrt X\|F_U\|_2\gg X\)。

## 3. 有理点附近的局部均方

设 \(e(t)=e^{2\pi it}\)，\(f\in\{\mu,\lambda\}\)，并记
\[
S_f(N,\alpha)=\sum_{1\le n\le N} f(n)e(n\alpha).
\]
本节证明在 Dirichlet GRH 下，对任意 \(\epsilon>0\)、整数 \(N\ge3,\ q\ge1,\ h\)，以及实数 \(H\ge1\)，有
\[
\int_{-1/(2H)}^{1/(2H)} |S_f(N,h/q+\beta)|^2\,d\beta
 \ll_{\epsilon} q^4 N^{1+\epsilon}/H. \tag{3.1}
\]
常数对 \(f\) 的两种取值一致。积分在实变量 \(\beta\) 上按给定长度计算，频率差可按模 \(1\) 理解。

**有理扭曲的 Dirichlet 级数。** 设 \(c(n)=f(n)e(hn/q)\)，
\(D(s)=\sum_{n\ge1}c(n)n^{-s}\)（最初在 \(\Re s>1\) 定义）。对剩余类 \(b\bmod q\)，取 \(d=(b,q)\)，约定 \((0,q)=q\)。写 \(n=dm\)，则 \(m\equiv b/d\bmod q/d\) 是约化类。模 \(1\) 使用唯一字符。对 \(\mu\)，若 \(d\) 含平方因子则该类恒为零。否则
\(\mu(dm)=\mu(d)\mu(m)\mathbf1_{(m,d)=1}\)，把附加互素条件并入模 \(d\) 的主字符。对 \(\lambda\)，直接用 \(\lambda(dm)=\lambda(d)\lambda(m)\)。在约化类上展开字符，归一化系数的绝对值之和为 \(1\)，所得字符的模数整除 \(q\)。乘以常数 \(e(hb/q)f(d)d^{-s}\) 后，各字符级数分别为
\[
 \frac1{L(s,\chi)},\qquad
 \frac{L(2s,\chi^2)}{L(s,\chi)}.
\]
第二个恒等式由 \((1+\chi(p)p^{-s})^{-1}=(1-\chi(p)p^{-s})/(1-\chi(p)^2p^{-2s})\) 的 Euler 乘积得到。第二个分子在 \(\Re s\ge1/2+\eta>1/2\) 的绝对值至多 \(\zeta(1+2\eta)\)。主字符在 \(s=1\) 的分母极点给倒数的零点。两种级数均在 \(\Re s>1/2\) 全纯。

在 Paper 4 的逆 \(L\) 函数引理中取环境尺度为 \(\lceil\max(q,3+|t|)\rceil\)，固定多项式指数 \(K=1\)。于是对 \(1/2+\eta\le\sigma\le2\)、任意 \(\nu>0\)，有
\[
 |D(\sigma+it)|\ll_{\eta,\nu} q^{1+\nu}(3+|t|)^\nu. \tag{3.2}
\]
这里对至多 \(q\) 个剩余类取绝对值，并使用 \(d^{-\sigma}\le1\)。

**Perron 与 Mellin–Plancherel。** 令 \(A(x)=\sum_{1\le n\le x}c(n)\)，并约定 \(A(x)=0\) 对 \(0<x<1\)。对任意 \(\kappa>0\)，Paper 4 的锐截断 Perron 公式给出
\[
 |A(x)|\ll_{\kappa}q^2(1+x)^{1/2+\kappa}. \tag{3.3}
\]
具体地，对 \(x\ge1\) 取 \(x_0=\lfloor x\rfloor+1/2\)，在 \(c_0=1+1/\log(2x_0)<2\) 处以高度 \(T_0=(2x_0)^6\) 截断，误差为 \(O(x_0\log(2x_0)/T_0)\)。将轮廓移至 \(\sigma_0=1/2+\eta_0\)。由 (3.2) 得竖边 \(O_{\eta_0,\nu_0}(q^{1+\nu_0}x_0^{\sigma_0} T_0^{\nu_0}\log(2T_0))\)，两条横边合计 \(O_{\eta_0,\nu_0}(q^{1+\nu_0}x_0 T_0^{-1+\nu_0})\)。取 \(0<\eta_0,\nu_0<\min(1/16,\kappa/20)\) 即得 (3.3)。

固定 \(\sigma=1/2+\eta\) 且 \(0<\kappa<\eta<1/4\)。由 (3.3)，\(x^{-\sigma}A(x)\) 属于 \(L^1(dx/x)\cap L^2(dx/x)\)。逐项积分在 \(\Re s>1\) 给出 \(\int_0^\infty A(x)x^{-s}\,dx/x=D(s)/s\)。绝对收敛和全纯性将等式延拓至 \(\Re s>1/2+\kappa\)。因此按 \(u=\log x\) 的 Fourier 变换，\(x^{-\sigma}A(x)\) 的 Mellin 变换在直线 \(\Re s=\sigma\) 上为 \(D(s)/s\)，逆变换使用 \(1/(2\pi)\) 归一化。

对 \(M\ge H\)，设 \(T=M/H\ge1\)。在此 Mellin 变换上以 \(|t|=T\) 切开，记还原 \(x^\sigma\) 后的两部分为 \(A_{\rm lo}\) 与 \(A_{\rm hi}\)，于是 \(A=A_{\rm lo}+A_{\rm hi}\) 几乎处处。低频积分在有限区间上绝对收敛，且可微，
\[
 A_{\rm lo}'(x)=\frac1{2\pi}\int_{|t|\le T}D(\sigma+it)x^{\sigma+it-1}\,dt.
\]
由 \(A_{\rm lo}(x+H)-A_{\rm lo}(x)=\int_0^H A_{\rm lo}'(x+v)\,dv\)、Cauchy–Schwarz 及 Mellin–Plancherel，
\[
\begin{aligned}
 \int_M^{2M}|A_{\rm lo}(x+H)-A_{\rm lo}(x)|^2\,dx
 &\le H^2\int_M^{3M}|A_{\rm lo}'(x)|^2\,dx\\
 &\ll H^2 M^{2\sigma-1}\int_{|t|\le T}|D(\sigma+it)|^2\,dt .
\end{aligned}
\]
对高频分开估计两个端点。平移 \(x\mapsto x+H\) 仍留在 \([M,3M]\)，故
\[
 \int_M^{2M}|A_{\rm hi}(x+H)-A_{\rm hi}(x)|^2\,dx
 \ll M^{2\sigma+1}\int_{|t|>T}|D(\sigma+it)/(\sigma+it)|^2\,dt .
\]
若 \(0<\nu<1/4\)，(3.2) 分别将右端控制为
\[
 \ll_{\eta,\nu}q^4 H^2 M^{2\sigma-1}T^{1+2\nu},\qquad
 \ll_{\eta,\nu}q^4 M^{2\sigma+1}T^{-1+2\nu}.
\]
代入 \(T=M/H\)，两式都为 \(O_{\eta,\nu}(q^4 H^{1-2\nu} M^{2\sigma+2\nu})\)。

**有限区间与局部 Fourier 界。** 先设 \(1\le H\le N\)。令 \(B_N(x)=\sum_{x<n\le x+H,\ 1\le n\le N}c(n)\)。它在 \([-H,N]\) 外为零。区间 \([-H,H]\cup[N-H,N]\) 上用 (3.3) 对截断后的两个前缀求和，贡献 \(O_\kappa(q^4 H N^{1+2\kappa})\)，重叠部分只需计一次。其余 \(x\in[H,N-H]\)，有 \(B_N(x)=A(x+H)-A(x)\)。取 \(M=2^jH\)，在 \([M,2M]\) 上用前述估计。由于 \(H\ge1\)，且 \(\sum_{2^j H\le N}(2^jH)^{2\sigma+2\nu}\ll N^{2\sigma+2\nu}\)，取 \(2\eta+2\nu\le\epsilon,\ 2\kappa\le\epsilon\) 得
\[
 \int_{\mathbb R}|B_N(x)|^2\,dx\ll_\epsilon q^4 HN^{1+\epsilon}.
\]
将 \(B_N\) 写成点质量 \(\sum_{n\le N}c(n)\delta_n\) 与区间核 \(\mathbf1_{[-H,0]}\) 的卷积。区间端点只影响零测集。该核的 Fourier 变换绝对值是 \(|\sin(\pi H\beta)/(\pi\beta)|\)，在 \(|\beta|\le 1/(2H)\) 上至少为 \(2H/\pi\)，在 \(\beta=0\) 按连续值 \(H\) 理解。由实线 Plancherel 得 \(1\le H\le N\) 时的 (3.1)。若 \(H>N\)，对 \(A(x)\) 的前缀界作 Abel，在 \(|\beta|\le1/(2H)\) 上损失至多 \(1+2\pi|\beta|N=O(1)\)，直接得同一结论。

## 4. 定理 2 的证明

### 4.1 宽弧上的长素数局部均方

写 \(L=\log N\)、\(C_q=\mu(q)/\varphi(q)\)，并记
\[
S_Z(\alpha)=\sum_{p\le Z}e(p\alpha),\qquad
V_Z(\eta)=\sum_{2\le n\le Z}\frac{e(n\eta)}{\log n},\qquad
F_y(\alpha)=\sum_{1\le a\le N}f(a)R_y(a)e(a\alpha).
\]
这里 \(S_Z\) 按素数计数。由 Fourier 正交，
\[
T_f(N;P,y)=\int_{\mathbb T}S_P(\alpha)S_N(\alpha)F_y(\alpha)e(-N\alpha)\,d\alpha .
\tag{P1.1}
\]
下面的宽弧归约仅使用 \(\lvert fR_y\rvert\le1\)。

先给出所需的锐截断估计。设 \(q\) 为多对数大小，\((h,q)=1\)，且 \(N^{-1}\le\xi\le 1/(8q^2)\)。在 GRH 下，
\[
\int_{-\xi}^{\xi}\lvert S_N(h/q+\eta)-C_qV_N(\eta)\rvert^2\,d\eta
\ll N\xi\,q^{6}L^{6}.
\tag{P1.2}
\]
为证明此式，记
\[
V_\infty(\eta)=\sum_{n\ge1}e^{-n/N}e(n\eta),\qquad
B_\chi(\eta)=\sum_{n\ge1}\Lambda(n)\chi(n)e^{-n/N}e(n\eta)
-\mathbf1_{\chi=\chi_0}V_\infty(\eta).
\]
在 \(|\eta|\le1/2\) 上，\(V_\infty(\eta)=(N^{-1}-2\pi i\eta)^{-1}+O(1)\)，由几何级数及其在零点附近的 Laurent 展开得到。Languasco–Perelli §5 (25) 对 \(q\le R\le N\)、弧宽 \(1/(qR)\) 给出 \(\int_{|\eta|\le1/(qR)}|B_\chi(\eta)|^2d\eta\ll NL^2/(qR)\)。因此对 \(1/N\le\nu\le\min(1/2,1/q^2)\) 有 \(\int_{|\eta|\le\nu}|B_\chi|^2\ll N\nu L^2\)。取 \(R=\lfloor1/(q\nu)\rfloor\) 即可。后续卷积使用的 \(2\xi\) 和倍增半径至多为 \(\min(1/2,1/q^2)\)。该式用于指数加权和。原文 §5 说明直接对锐端点的 Gallagher 积分须补两个端点区间。 [Languasco–Perelli，Mathematika 43 (1996)，§5，式 (25)](https://doi.org/10.1112/S0025579300011827)

取 \(K_N(\eta)=\sum_{2\le n\le N} e^{n/N}e(n\eta)/\log n\)。圆周卷积 \(B_\chi*K_N\) 恰为 \(\sum_{2\le n\le N}(\Lambda(n)\chi(n)-\mathbf1_{\chi=\chi_0})e(n\eta)/\log n\)。对权 \(e^{t/N}/\log t\) 作 Abel 求和。它的上确界与总变差均为 \(O(1)\)，故 \(|K_N(\eta)|\ll\min(N,\|\eta\|_{\mathbb T}^{-1})\)、\(\|K_N\|_1\ll L\)。卷积中 \(\|t\|_{\mathbb T}\le2\xi\) 的部分以 Young 不等式估计，平方均方为 \(O(N\xi L^4)\)。在 \(2\xi<\|t\|_{\mathbb T}\le (2q^2)^{-1}\) 按倍增区间求和。每个尺度 \(r\) 上，\(\lvert K_N(\eta-t)\rvert\ll r^{-1}\)。取该层外径 \(\nu_r=\min(2r,(2q^2)^{-1})\)，则 \(\int_{\|t\|\le\nu_r}|B_\chi(t)|\,dt\ll \sqrt N\,rL\)，故每层点态代价 \(O(\sqrt N L)\)，共 \(O(L)\) 层。其余部分以全圆 Parseval 给出的 \(\|B_\chi\|_2\ll\sqrt N L\) 和 \(|K_N(\eta-t)|\ll q^2\) 控制。于是单个特征的锐截断误差平方均方为 \(O(N\xi q^4L^4)\)。

在单位类上展开 \(e(hn/q)\) 的特征系数，主特征系数为 \(C_q\)，所有系数绝对值之和至多 \(q\)。删去素数幂的点态代价 \(O(\sqrt N L)\)，非单位素数只有 \(p\mid q\)，点态代价 \(O(L)\)。三者给出 (P1.2)。

**平方根级特征素数前缀。** 这里及 §4.3、§4.4、§5.3 需要 GRH 下的一致前缀界。记 \(\delta_\chi=\mathbf1_{\chi=\chi_0}\)，其中 \(\chi_0\) 是模 \(q\) 的主特征。对 \(q\ge1\)、实数 \(x\ge2\) 有
\[
\sum_{p\le x}\chi(p)
=\delta_\chi\sum_{2\le n\le x}\frac1{\log n}
+O\!\left(\sqrt x\,\log^2(2qx)\right).
\tag{P1.2a}
\]
引理 1.1 使用 Paper 4 的 `prime-characters`，其 \(O(x^{3/4}L^{O(1)})\) 精度足以处理 §6 的筛。此处的平方根精度来自 Kandhil–Languasco–Moree (2026) 引理 1–2 及式 (26)–(27)。具体地，对本原特征在高度 \(Z=x\) 截断显式公式，主项为 \(\delta_\chi x\)，零点项为 \(-\sum_{|\gamma|\le x} x^{1/2+i\gamma}/(1/2+i\gamma)\)，截断误差为 \(O(\log^2(2qx))\)。若用半权端点公式，恢复整数端点的代价至多 \(\log x\)。

逐单位高度的零点计数为 \(O(\log(2q(j+2)))\)（\(j\le|\gamma|<j+1\)，含重数），故 \(\sum_{|\gamma|\le x}(1+|\gamma|)^{-1}\ll\log^2(2qx)\)。非本原特征与诱导它的本原特征之差只来自删去的 Euler 因子，即 \(p^k\le x,\ p\mid q\) 上的项，代价 \(O(\omega(q)\log x)\)。这也处理由模 \(1\) 的特征诱导的主特征。去除指数至少为二的素数幂再损失 \(O(\sqrt x\log x)\)。最后对 \(1/\log t\) 作 Abel 求和，主项化为 \(\delta_\chi\int_2^x dt/\log t+O(1)\)，再以单调性将积分换成离散和，得到 (P1.2a)。取两前缀之差可用于任意素数区间。[Kandhil–Languasco–Moree，Math. Ann. 394 (2026)，§2，引理 1–2 及式 (26)–(27)](https://doi.org/10.1007/s00208-026-03383-y)

**引理 4.1（宽弧到窄弧）。** 给定 \(M>0\)，可依次选 \(B,K,C\) 使 \(Q=\lfloor L^B\rfloor,\ H_0=P/Q,\ R=\lfloor H_0\rfloor,\ W=L^K\)。若 \(L^C\le P\le N\)，令
\[
\xi_0=1/R,\qquad \xi_1=\min(\xi_0,W/N),\qquad W_1=N\xi_1 .
\]
则有
\[
T_f(N;P,y)=
\sum_{q\le Q}\sum_{h\bmod q}^{*} C_q e(-Nh/q)
\int_{-\xi_1}^{\xi_1} S_P(h/q+\eta)V_N(\eta)F_y(h/q+\eta)e(-N\eta)\,d\eta
+O_M(\pi(P)N L^{-M}).
\tag{P1.3}
\]
在该公式中也可把 \(S_P(h/q+\eta)\) 换成 \(C_qV_P(\eta)\)，代价仍为 \(O_M(\pi(P)N L^{-M})\)。

**证明。** 取 \(C>3B+3\)。宽弧 \(|\eta|\le \xi_0\) 两两不交，因不同的约化中心相距至少 \(Q^{-2}\)。Dirichlet 逼近在补集给出 \(Q<q\le R\)、\(|\alpha-h/q|\le1/(qR)\le q^{-2}\)。§4.5 的 Vaughan 估计在这个分母范围内给出 \(|S_P(\alpha)|\ll P L^4(Q^{-1/2}+P^{-1/10})\)。具体地，筛去第三小项以前的 I 型界是 \(O((P/q+P^{2/5}+q)L^4)\)，II 型每个倍增盒的界为 \(O(PL^{3/2}(q^{-1/2}+(q/P)^{1/2}+P^{-1/10}))\)。以 \(q/P\le1/Q\) 后作 Abel 即得所述上界。由全圆 Parseval，次弧贡献至多 \(O(PL^4(Q^{-1/2}+P^{-1/10})\sqrt{\pi(N)N})\)。

在宽弧以 (P1.2) 代入长素数核。对 \(F_y\) 用全圆 \(L^2\) 范数 \(\le\sqrt N\)，短素数取上确界 \(\le\pi(P)\)。总误差至多 \(O(\pi(P)N Q^4 L^3/\sqrt R)\)。由 Abel 求和，\(|V_N(\eta)|\ll\min(N,\|\eta\|_{\mathbb T}^{-1})\)。若 \(\xi_1<\xi_0\)，则 \(\int_{|\eta|\ge W/N}|V_N|^2\ll N/W\)，对至多 \(Q^2\) 个中心及 \(F_y\) 作 Cauchy–Schwarz 给出误差 \(O(\pi(P)N Q^2/\sqrt W)\)。若两半径相等，无此误差。

最后按单位群展开加法特征，使用 (P1.2a) 并对 \(e(n\eta)\) 作 Abel 求和。非单位素数只来自 \(p\mid q\)。对 \(|\eta|\le\xi_1\) 有
\[
S_P(h/q+\eta)=C_q V_P(\eta)+O\bigl(q\sqrt P\,L^2(1+P|\eta|)\bigr).
\]
具体地，(P1.2a) 对 \(t\le P\) 的误差一致为 \(O(\sqrt P L^2)\)，主特征在加法展开中的系数为 \(C_q\)。在窄弧 \(P|\eta|\le W\)。以 \(\|V_N\|_1\ll L\)、\(\|F_y\|_\infty\le N\) 求和，换短素数核的误差至多 \(O(N\sqrt P\, Q^3 L^3(1+W))\)。先取 \(B>4(M+10)\)，再取 \(K>4B+2M+10\)，最后充分增大 \(C\) 即使每项误差均至多 \(\pi(P)N L^{-M}\)。这里 \(W_1\ge\min(W,Q)\)。∎

### 4.2 窄弧上的分块 Bonferroni 展开

设 \(2\le y<N\)，\(D=N^{1/4}\)，\(s=\log D/\log y\)。证明中取 \(s\ge8\)。把 \(p\le y\) 分入 \(y^{2^{-(j+1)}}<p\le y^{2^{-j}}\) 的块 \(\mathcal P_j\)，\(0\le j<J\)，其中 \(J\) 最小使 \(y^{2^{-J}}<2\)。各块素数倒数之和均为 \(O(1)\)，由 Mertens 估计及最后一块包含的素数有界得到。取 \(k\) 为不超过 \(s/4\) 的最大偶数。对 \(n\) 令 \(m_j(n)\) 为第 \(j\) 块中整除 \(n\) 的素数数目，并置
\[
B_j^+(n)=\sum_{\ell=0}^k(-1)^\ell\binom{m_j(n)}{\ell},
\quad
E_j(n)=\binom{m_j(n)}{k+1},\quad
I_j(n)=\mathbf1_{m_j(n)=0}.
\]
Bonferroni 不等式给出 \(0\le I_j\le B_j^+\) 与 \(B_j^+-I_j\le E_j\)。故
\[
0\le \prod_j B_j^+(n)-R_y(n)\le \sum_{j<J}E_j(n)\prod_{i\ne j}B_i^+(n).
\tag{P1.4}
\]
展开两侧多项式。每项的平方自由除数 \(d\) 满足
\[
\log d\le(k+1)\log y\sum_{j<J}2^{-j}\le 2(k+1)\log y\le\log D .
\tag{P1.5}
\]
在每个乘积内，除数决定各块中的素数集合，系数的绝对值至多一。对右侧每个乘积求和，用 \(\lfloor N/d\rfloor=N/d+O(1)\) 的误差总计 \(O(D)\)。主项是独立 Bernoulli 模型的期望，其中素数 \(p\) 入选的概率 \(1/p\)。每块的 \(\mathbb E E_j\le C_0^{k+1}/(k+1)!\)，而 \(\mathbb E B_j^+\le1+\mathbb E E_j\)。写 \(\varepsilon_k=(e C_0/(k+1))^{k+1}\)，可得
\[
\sum_{n\le N}\left|\prod_j B_j^+(n)-R_y(n)\right|
\ll NJ\varepsilon_k\exp(J\varepsilon_k)+JD .
\tag{P1.6}
\]
若 \(s\gg\log L\)，\(J=O(1+\log L)\)，故第一项为 \(O(N\exp(-c_0 s\log s))\)，其中 \(c_0>0\) 为绝对常数，起始阈值可依赖 \(\gg\) 中的常数。

对每个展开的 \(d\le D\)，写 \(a=dm\)。在 \(\lambda\) 情形用完全乘法性，在 \(\mu\) 情形用 \(\mu(dm)=\mu(d)\mu(m)\mathbf1_{(m,d)=1}\)。固定 \(m\bmod q\)，按与 \(q\) 的 gcd 缩成单位类，把 \(d\) 的附加互素条件及 \(\mu\) 的缩类互素条件并入主特征。所用模数为 \(N^{O(1)}\)，因此 (1.1) 和 Abel 给出
\[
\left|\sum_{\substack{a\le N\\d\mid a}}f(a)e(a(h/q+\eta))\right|
\ll_{\varepsilon}q(1+W)N^\varepsilon\sqrt{N/d}\qquad (|\eta|\le\xi_1).
\]
遍历 \(d\le D\) 的损失是 \(O(\sqrt D)\)，故
\[
|F_y(h/q+\eta)|\ll_\varepsilon q(1+W)N^{5/8+\varepsilon}
+N e^{-c_0s\log s}+JD
\qquad(s\gg\log L).
\tag{P1.7}
\]
若 \(1\le y<2\)，则 \(R_y\equiv 1\)，只需 \(d=1\) 的窄弧估计。配合 (P1.3)，它同样适用于 \(P\ge L^{C(M)}\)。对 \(y=\exp(L^\alpha)\)、固定 \(0<\alpha<1\) 有 \(s=L^{1-\alpha}/4\)，对 \(y=N^{c/\log L}\)、固定 \(c>0\) 有 \(s=(\log L)/(4c)\)。两例均使 (P1.7) 右端对任意固定 \(M\) 为 \(O(NL^{-M})\)。代回 (P1.3)，使用 \(\|V_N\|_1\ll L\) 和多对数个中心，得定理 2(a) 的任意对数幂节省。\(\exp(\sqrt L)\) 是 Paper 4 二元粗糙奇偶结果的范围端点，其二元估计要求 \(0<\alpha_0<1/2\)。这里的三元估计覆盖该端点及其上的所有固定伸展指数尺度。

### 4.3 最大素因子分组与主特征归约

**引理 4.2（最大素因子分组）。** 对 \(y\ge2\)、模 \(q\) 的非主特征 \(\chi\)，以及 \(t\ge2\)，Dirichlet GRH 给出
\[
\left|\sum_{a\le t} f(a)R_y(a)\chi(a)\right|
\ll 1+\frac{t}{\sqrt y}\log^2(2qt).
\tag{P1.8}
\]
同一式适用于 \(f=1\)。把 \(a>1\) 唯一写成 \(mp\)，其中 \(p=P^+(a)>y\) 且 \(m\le t/y\)。在 \(f=\mu\) 时可用 \(p>P^+(m)\)，因为等号对应的项为零。在 \(f=\lambda,1\) 时保留 \(p\ge P^+(m)\)。约定 \(P^+(1)=1\)。固定粗糙的 \(m\)，剩下的 \(p\) 在由这两个下界和 \(p\le t/m\) 决定的区间内。由 (P1.2a)，非主特征在两个端点的素数前缀之差为 \(O(\sqrt{t/m}\log^2(2qt))\)。对 \(m\le t/y\) 求和，再加 \(a=1\) 即得 (P1.8)。∎

设 \(2\le y\le N\)、\(q\le Q\)、\(q<y\) 且 \((h,q)=1\)。所有粗糙数都是模 \(q\) 的单位。对 \(t\le N\) 使用 (P1.8)，通过单位类正交和 Abel，在窄弧 \(|\eta|\le\xi_1\) 得到
\[
F_y(h/q+\eta)=C_q F_y(\eta)+O\!\left(q(1+W)\left(1+\frac N{\sqrt y}\right)L^2\right).
\tag{P1.9}
\]
误差中的 \(1\) 保留 \(a=1\) 在非主特征上的贡献。当 \(\exp(L^{3/5})\le y\le N\) 时，给定的 \(Q,W\) 下该误差经 (P1.3) 积分仍可吸收到任意固定对数幂节省。

由于 \(\sum_q\varphi(q)|C_q|^3<\infty\)，把三主项积分从窄弧延到全圆的误差至多 \(O(\pi(P)N/\sqrt{W_1})\)。这里对 \(V_N\) 的尾用 \(L^2\) 界，对 \(F_y\) 用 Parseval。由 \(c_q(-N)=c_q(N)\)、\(|c_q(N)|\le\varphi(q)\) 及 \(\varphi(q)\gg_\varepsilon q^{1-\varepsilon}\)，将分母和补成 \(\mathfrak S_3(N)\) 的尾误差因子为 \(O_\varepsilon(Q^{-1+\varepsilon})\)，对 \(N\) 一致。代回 (P1.3) 并取相应的 \(B,K,C\)，得到
\[
T_f(N;P,y)=\mathfrak S_3(N)
\sum_{2\le m\le P}\frac{1}{\log m}
\sum_{\substack{n+a=N-m\\ n\ge2,\ a\ge1}}
\frac{f(a)R_y(a)}{\log n}
+O_M(\pi(P)N L^{-M}),\quad \exp(L^{3/5})\le y\le N.
\tag{P1.10}
\]
该式是全圆 Fourier 正交的离散卷积。二、三项的截断边界已由条件 \(n+a=N-m\) 自动实施。
### 4.4 Dickman 主项及其边界

令
\[
M_f(t;y)=\sum_{1\le a\le t} f(a)R_y(a),\qquad u_t=\frac{\log t}{\log y},\qquad u=\frac{L}{\log y}.
\]
Dickman 微分方程给出 \(v\rho_{\rm D}(v)=\int_{v-1}^v\rho_{\rm D}(w)\,dw\)（\(v\ge1\)）。这排除有限的首个零点，故 \(\rho_{\rm D}\) 在每个有限的 \(v\ge0\) 处严格为正。

取 \(z=N/L^{J_0}\)，其中 \(J_0>2\) 为可调的固定常数。在 \(z\le t\le N,\ y\ge\exp(L^{3/5}),\ y\le z/2\) 的范围，Lachand–Tenenbaum (1.4) 给出
\[
M_f(t;y)=
-\frac{t}{\log t}\,\rho_{\rm D}(u_t-1)
+O\!\left(\frac{t\,\rho_{\rm D}(u_t-1)\log(u_t+1)}
               {\log t\,\log y}+\frac y{\log y}+\frac N y\right).
\tag{P1.11}
\]
这里其适用范围的下界可取 \(\exp((\log t)^{2/5+\kappa})\)，例如 \(\kappa=1/10\)。原等式的主项 \(t\rho_{\rm D}'(u_t)/\log y\) 由延迟微分方程变成所示系数。Liouville 与 Möbius 只在粗糙的非平方自由数上有差，项数至多 \(N\sum_{p>y}p^{-2}\ll N/y\)。 [Lachand–Tenenbaum，Quart. J. Math. 66 (2015)，式 (1.4)](https://tenenb.perso.math.cnrs.fr/PPP/note-som-crib.pdf#page=2)

先令 \(y=N^\delta\)，\(0<\delta<1\) 固定。对 \(z\le t\le N\)，(P1.11) 给
\[
M_f(t;y)=-d_\delta t/L + o_\delta(N/L),\qquad
d_\delta=\rho_{\rm D}(1/\delta-1),
\tag{P1.12}
\]
其中 \(t\) 的误差一致。下面给出卷积中使用的离散 Abel 步，也用于可变筛界。对 \(v=N-m\in[0,N]\)，只保留 \(z\le a,n\le v\)。剔去 \(a<z\) 或 \(n<z\) 总共至多 \(O(z)\) 项、权点态有界。若 \(v<2z\)，整个和至多 \(O(z)\)。其余情况下，权 \(1/\log(v-a)\) 在保留区间上的上确界加变差 \(O(1/L)\)。将累计和写成 \(-d_\delta t/L\) 加余项后，Abel 给出 \(o_\delta(N/L^2)\) 的误差。在线性累计和的部分，\(1/\log n=1/L+O(J_0\log L/L^2)\)，保留项数为 \(v+O(z+1)\)，故对所有 \(m\le P\) 一致有
\[
\sum_{\substack{n+a=N-m\\n\ge2,\ a\ge1}}\frac{f(a)R_y(a)}{\log n}
=-d_\delta\frac{N-m}{L^2}+o_\delta(N/L^2).
\tag{P1.13}
\]
实端点若移到相邻整数，代价 \(O(1)\)，已包括在上式误差中。由 (P1.2a) 的模 \(1\) 情形及对 \(N-m\) 的 Abel 求和，
\(\sum_{2\le m\le P}(N-m)/\log m=\sum_{p\le P}(N-p)+O(N\sqrt P L^2)\)，后项相对 \(\pi(P)N\) 可控为 \(O_M(L^{-M})\)（相应增大 \(C\)）。代回 (P1.10) 得
\[
T_f(N;P,N^\delta)
=-d_\delta\,\mathfrak S_3(N)\frac{\sum_{p\le P}(N-p)}{L^2}
+o_\delta\!\left(\frac{\pi(P)N}{L^2}\right).
\tag{P1.14}
\]
若 \(P=o(N)\)，\(\sum_{p\le P}(N-p)=(1+o(1))\pi(P)N\)。当 \(P\) 与 \(N\) 同阶，保留 (P1.14) 中的和。绝对收敛给出
\[
\mathfrak S_3(N)=\prod_{p\mid N}\bigl(1-(p-1)^{-2}\bigr)
\prod_{p\nmid N}\bigl(1+(p-1)^{-3}\bigr).
\]
在偶数处 \(p=2\) 的因子为零。在奇数处该因子等于二，其余乘积有绝对常数正下界。因此固定 \(\delta\) 的负主项在奇数处严格非零。

当 \(\delta\ge1/2\)，每个 \(1<a\le N\) 的 \(y\)-粗数都是素数。于是精确恒等式为
\[
T_f(N;P,y)=
-\#\{p_1+p_2+p_3=N:\ p_1\le P,\ p_3>y\}
+\#\{p_1+p_2=N-1:\ p_1\le P\}.
\tag{P1.15}
\]
末项至多 \(\pi(P)\)，而 \(d_\delta=1\)。在 Harm (2026) 定理 2.6 中，GRH 下的纯三素数计数采用两条长素数窗口 \((Y,2Y]\) 与 \((N-2Y,N-Y]\)，短素数不超过 \(U\)，参数满足
\[
\sqrt N\,L^{2+\varepsilon}\le Y\le N/2,\qquad
L^{4+\varepsilon}\le U\le Y/L^{\varepsilon}.
\]
在奇数 \(N\) 上该定理给出同阶估计。对 \(P=\exp(L^\beta)\) 和 \(P=N^\theta\)（\(0<\beta,\theta<1\) 固定），取 \(Y=N/2\)、\(U=P\)，引理 5.4 给出加权渐近，引理 3.1 去权后，一个长素数在 \((N/2,N]\)、另一个在 \((0,N/2]\) 的指定朝向计数为 \((1+o(1))\mathfrak S_3(N)\pi(P)N/(2L^2)\)。

交换两个长素数给出互不相交的第二朝向。两个长素数均超过 \(N/2\) 不可能，均不超过 \(N/2\) 时各自至少为 \(N/2-p_1\)，因此漏计 \(O(\pi(P)P)\) 个三元组。再排除 \(p_3\le N^\delta\)，至多减去 \(\pi(P)\pi(N^\delta)\) 个三元组。对上述 \(P\) 和固定 \(1/2\le\delta<1\)，两项之和为 \(o(\pi(P)N/L^2)\)。偶数 \(N\) 的三素数项必含 \(2\)，给出 \(O(\pi(N)+\pi(P))=o(\pi(P)N/L^2)\)。因此 \(\delta\ge1/2\) 的退化主项在这两类短端上与 Harm 的结果实质重叠。本文的增量是 \(\delta<1/2\) 时带符号粗糙复合数的贡献，以及 2(a) 的筛界一致性和可变 \(y\) 的 Dickman 阈值。[Harm 2026，定理 2.6、引理 3.1 与 5.4](https://arxiv.org/html/2605.19566v1)

**可变 \(y\) 的阈值。** 以下取 \(u\to\infty\)，即 \(y=N^{o(1)}\)，并在 \(y<2\) 时直接使用无筛估计。由 Dickman 积分等式和单调性，
\(\log\rho_{\rm D}(v)=-v\log v+O(v\log\log v)\) 当 \(v\to\infty\)。上界逐步用 \(\rho_{\rm D}(v)\le \rho_{\rm D}(v-1)/v\)。下界在积分左端保留一段长度 \(\varepsilon=1/\log v\)，以步长 \(1-\varepsilon\) 迭代 \(\rho_{\rm D}(t)\ge\varepsilon\,\rho_{\rm D}(t-1+\varepsilon)/t\) 到 \(t\le1\)。故 \(d_y:=\rho_{\rm D}(u-1)\) 超过任意给定对数幂节省的精确条件是
\[
d_y= L^{-\omega(1)}
\quad\Longleftrightarrow\quad
u\log u/\log L\longrightarrow\infty.
\tag{P1.16}
\]
当 \(y\le\exp(L^{3/5})\)，分块展开已给任意对数幂节省。当 \(y\ge\exp(L^{3/5})\)，在 \(z\le t\le N\) 有 \(u_t/u=1+O_{J_0}(\log L/L)\)。若 \(u\log u/\log L\to\infty\)，(P1.11) 的右侧对任意 \(M\) 为 \(O(NL^{-M})\)；对被截去的端点择 \(J_0\) 足够大，(P1.10) 和上述 Abel 步即给 \(T_f\ll_M\pi(P)N L^{-M}\)。

在 \(u\log u\le M_0\log L\) 的任一子序列上，\(d_y\ge L^{-2M_0}\) 最终成立，且 \(u=O_{M_0}(\log L)\)，因此 \(y\ge\exp(L^{3/5})\)。为得到相对主项，用积分式在左半段两次得到 \(\rho_{\rm D}(v)\ge \rho_{\rm D}(v-1)/(4v(v-1/2))\)（\(v\ge2\)），从而 \(\lvert(\log\rho_{\rm D})'(v)\rvert\ll 1+v\)。在 \(z\le t\le N\) 有 \(\lvert u_t-u\rvert=O_{J_0}(u\log L/L)\)，所以 \(\rho_{\rm D}(u_t-1)=(1+o(1))d_y\) 一致。(P1.11) 于是给 \(M_f(t;y)=-d_y t/L+o(d_y N/L)\)，其中 \(y/\log y\) 和 \(N/y\) 均比 \(d_yN/L\) 小任意固定对数幂。取 \(J_0,M>2M_0+4\)，(P1.10) 与 Abel 步给 (P1.14) 的可变版本，系数为 \(d_y\)，误差为 \(o(d_y\pi(P)N/L^2)\)。对奇数 \(N\)，P1 的各个 \(C(M)\) 可用时，这个正系数的下界排除任意对数幂节省。两种固定短端 \(P=\exp(L^\beta)\)（\(0<\beta<1\) 固定）和 \(P=N^\theta\)（\(0<\theta<1\) 固定）都满足所需的下界。

最后，不论 \(u\to\infty\) 的速度如何，\(y\ge\exp(L^{3/5})\) 时 (P1.11) 在 \(t\ge z\) 一致给出 \(M_f(t;y)=o(N/L)\)，因为 \(u_t\to\infty\)。由 (P1.10) 和 Abel 步得到 \(T_f=o(\pi(P)N/L^2)\)。对 \(2\le y<\exp(L^{3/5})\) 使用分块展开，对 \(1<y<2\) 使用 §4.2 的 \(d=1\) 窄弧估计并代回 (P1.3)，也得到这一估计。后一分支同样覆盖 \(P\ge L^{C_1}\)。因此在整个次幂尺度 \(1<y=N^{o(1)}\) 上，\(T_f=o(\pi(P)\pi(N)/\log y)\)，对 \(N\) 的奇偶性一致。∎

### 4.5 无筛情形的显式幂次节省

固定 \(0<\theta<1\)，取 \(P=N^\theta\)，记 \(L=\log N\)，并设
\[
 Q_0=P^{1/16},\qquad H=\frac{P}{4Q_0},\qquad R=\lceil2H\rceil.
 \tag{4.1}
\]
以下取 \(N\) 足够大，使 \(H\ge1,\ Q_0\ge2,\ R\le P/Q_0\)。不足此门槛的有限个 \(N\) 由平凡界吸收，若 \(\pi(P)=0\) 则和为空。主弧 \(\mathfrak M\) 为圆周上以所有约化 \(h/q\)（\(1\le q\le Q_0\)）为中心、半径 \(1/(2H)\) 的弧之并。次弧 \(\mathfrak m\) 为补集。由 Dirichlet 逼近，每个次弧 \(\alpha\) 有约化逼近 \(h/q\) 满足
\[
 Q_0<q\le R,\qquad |\alpha-h/q|\le \frac{1}{qR}\le\frac{1}{q^2}.
 \tag{4.2}
\]
第一条下界来自 \(R\ge2H\)，因为 \(q\le Q_0\) 时该逼近会将 \(\alpha\) 放进主弧。

**短素数次弧界。** 记 \(\|t\|_{\mathbb T}\) 为到最近整数的距离。若 \(|\alpha-h/q|\le q^{-2}\)、\((h,q)=1\)，则在任意至多 \(\lfloor q/2\rfloor\) 个连续整数中，任意两个 \(\alpha d\) 的模 \(1\) 距离至少 \(1/(2q)\)。因为非零指标差不超过 \(q/2\)，约化网格点至少相距 \(1/q\)，扰动至多 \(1/(2q)\)。按到整数的距离分箱，仅靠近整数的 \(O(1)\) 个点需使用平凡截断 \(V\)，其余点按调和级数求和。因此
\[
 \sum_{1\le d\le D}\min(V,\|\alpha d\|_{\mathbb T}^{-1})
 \ll (D/q+1)\bigl(V+q\log(2q)\bigr)\qquad (q\ge2,\ V>0).
 \tag{4.3}
\]
约定 \(1/0=+\infty\)。若 \(1\le d\le q/2\)，同一扰动论证还使每个点离整数至少 \(1/(2q)\)，这一段的倒数和为 \(O(q\log(2q))\)。有限几何和在任意长度不超过 \(V\) 的整数区间上界为 \(O(\min(V,\|t\|_{\mathbb T}^{-1}))\)（区间长度按整数点数计）。

令 \(U_0=V_0=\lfloor P^{1/5}\rfloor\)，星号在本段表示乘法 Dirichlet 卷积，脚标 \(\le\) 与 \(>\) 表示相应截断。由 \(\log=\Lambda*1\) 与 \(\mu*1=\mathbf1_{\{1\}}\)，有 Vaughan 恒等式
\[
 \Lambda
 =\mu_{\le U_0}*\log-\mu_{\le U_0}*\Lambda_{\le V_0}*1
   +\Lambda_{\le V_0}+\mu_{>U_0}*\Lambda_{>V_0}*1.
 \tag{4.4}
\]
为验证此式，可展开 \(\mu*\Lambda*1\)，先保留 \(\mu_{\le U_0}*\log\)，再用 \(\mu_{>U_0}*1=\mathbf1_{\{1\}}-\mu_{\le U_0}*1\) 展开 \(\Lambda_{\le V_0}\) 部分。

对任意实数 \(2\le x\le P\) 估计 \(\sum_{n\le x}\Lambda(n)e(n\alpha)\)。前两项的外因子 \(m\le Z=U_0V_0\)，其系数的绝对值不超过 \(1+\log m\)，因为第二项可用 \(\sum_{d\mid m}\Lambda(d)=\log m\)。内层是 \(n\le x/m\) 上的几何和或带 \(\log n\) 的几何和。后者用 Abel 求和至多损失 \(O(L)\)。对 \(m\le q/2\)，用 (4.3) 后的倒数和估计。对 \(m>q/2\)，用区间 \((M,2M]\) 作二进划分，非空块满足 \(M\ge q/4\)，于是 (4.3) 以 \(D=2M,\ V=P/M\) 给每块 \(O(P/q+(M+q)\log(2q))\)。求和并加入系数，前两项合计
\[
 \ll (P/q+Z+q)L^4 .
\]
第三项的绝对和不超过 \(V_0 L\)。

最后一项将外层系数写成 \(\mu(m)\)（\(m>U_0\)），内层系数写成 \(b(n)=\sum_{d\mid n,\,d>V_0}\Lambda(d)\)（\(n>V_0\)），满足 \(0\le b(n)\le\log n\)。在非空二进盒 \(m\in(M,2M],\ n\in(K,2K]\)、\(mn\le x\) 中，\(MK\le P\) 且 \(M,K\ll P^{4/5}\)。对 \(m\) 使用 Cauchy–Schwarz，再展开 \(n\) 层的平方。对每个 \(n_1,n_2\)，满足 \(mn_i\le x\) 的 \(m\) 在一个整数区间内。差 \(n_1-n_2=0\) 的总项数为 \(O(K)\)，每个非零差同样有 \(O(K)\) 个候选对。以 (4.3) 估计这些几何和，得到
\[
 |T_{M,K}|^2
 \ll MK L^2\left(M+\sum_{1\le d\le2K}\min(M,\|\alpha d\|_{\mathbb T}^{-1})\right)
 \ll MK L^3\bigl(M+MK/q+K+q\bigr).
\]
由 (4.2)，每盒平方根 \(\ll P L^{3/2}(Q_0^{-1/2}+P^{-1/10})\)，盒数 \(O(L^2)\)。上式及前三项合计，利用 \(Q_0=P^{1/16}\)，对所有 \(2\le x\le P\) 一致有
\[
 \left|\sum_{n\le x}\Lambda(n)e(n\alpha)\right|\ll P Q_0^{-1/2} L^4 .
\]
高次素数幂的总权重至多 \(\sum_{p\le\sqrt P}\log P\ll\sqrt P\,L\)，因每个底素数的幂指数数目乘 \(\log p\) 不超过 \(\log P\)。去掉这些项后用 \(1/\log t\) 作 Abel 求和，倍率由该权在 \([2,P]\) 上的有界变差控制，得到
\[
 \sup_{\alpha\in\mathfrak m}|S_{\mathbb P}(P,\alpha)|
 \ll P Q_0^{-1/2}L^4,\qquad
 S_{\mathbb P}(x,\alpha)=\sum_{p\le x}e(p\alpha). \tag{4.5}
\]

**三元积分。** 有限 Fourier 正交给出精确公式
\[
 \sum_{\substack{p_1+p_2+a=N\\p_1\le P,\ a\ge1}} f(a)
 =\int_{\mathbb R/\mathbb Z} S_{\mathbb P}(P,\alpha)S_{\mathbb P}(N,\alpha)
     S_f(N,\alpha)e(-N\alpha)\,d\alpha. \tag{4.6}
\]
两端素数均按素数计，\(a=1\) 依 \(\mu(1)=\lambda(1)=1\) 计入。任何被积和中的 \(p_2=N\) 或 \(a=N\) 项都无法经正交留下。公式保留 \(p=2\)，对一切 \(N\) 的奇偶性一致。由 Parseval，
\(\|S_{\mathbb P}(N,\cdot)\|_2^2=\pi(N)\)，
\(\|S_f(N,\cdot)\|_2^2\le N\)。
于是次弧的绝对贡献至多
\(O(PQ_0^{-1/2}L^4\sqrt{\pi(N)N})\)。Paper 4 的素数估计给 \(\pi(x)\asymp x/\log x\)（\(x\ge2\)），故相对 \(\pi(P)\pi(N)\) 的误差为 \(O_\theta(N^{-\theta/32}L^6)\)。

主弧使用 \(|S_{\mathbb P}(P,\alpha)|\le\pi(P)\)，长素数用全圆的 \(L^2\) 界，第三个因子用 (3.1)。主弧可以有重叠，取各弧积分之和仍给上界。分母 \(q\le Q_0\) 有至多 \(q\) 个中心，故 \(\sum_{q\le Q_0}q^5\ll Q_0^6\)，主弧的绝对贡献为
\[
 \ll_\epsilon \pi(P)\sqrt{\pi(N)}
               \left(\frac{Q_0^6 N^{1+\epsilon}}{H}\right)^{1/2}.
\]
除以 \(\pi(P)\pi(N)\) 后至多 \(O_\epsilon(L^{1/2}N^{\epsilon/2}\sqrt{Q_0^6/H})\)。由 (4.1)，\(Q_0^6/H=4P^{-9/16}\)。取 \(\epsilon=\theta/16\)，此比例为 \(O_\theta(N^{-\theta/4}L^{1/2})\)。两部分相加，得到任意固定 \(A>0\) 所需的 \(O_{A,\theta}(\pi(P)\pi(N)L^{-A})\)。

直接在 (4.6) 使用 Möbius 的逐点 Davenport 界，再给两个素数和取全圆 \(L^2\) 范数，会产生 \(N/\sqrt{\pi(P)\pi(N)}\)，其中含有 \(\sqrt{N/P}\)。这里次弧使用短端上界 (4.5)，主弧保留第三因子在弧宽 \(1/H\) 内的均方增益，分母求和的 \(Q_0^6\) 代价由 (4.1) 的幂次余量覆盖。

上述取参直接给出 \(O_\theta(\pi(P)\pi(N)N^{-\theta/32}L^6)\)。若要去掉这一对数损失，改取 \(Q_0=P^{1/12}\)，其余参数沿用 (4.1)。次弧相对误差为 \(O_\theta(P^{-1/24}L^6)\)，主弧由 \(Q_0^6/H=4P^{-5/12}\) 和 \(\epsilon=\theta/16\) 给出相对误差 \(O_\theta(P^{-17/96}L^{1/2})\)。两者均为 \(O_\theta(P^{-1/32})\)，得到定理 2 在 \(y=1\) 时的显式节省。

## 5. 定理 3 的证明

### 5.1 分块、冻结与粗糙序列的平方范数

写 \(L=\log X\)，固定 \(0<\delta<1/2\)。若 \(2L^7<H\le X\)，把窗等分为 \(\lceil H/L^7\rceil\) 个半开子窗，每个长度介于 \(L^7/2\) 和 \(L^7\)。各左端点 \(X'\) 满足 \(X\le X'\le 2X\)，故局部误差尺度 \(X'/(\log X')^2\asymp X/L^2\)，而各子窗的 \(H'/(\log X')^6\gg L\) 一致趋于无穷。下述坏点比例与误差在这些子窗上一致趋零，求和即可回到原窗。闭与半开的端点差可至多加一个坏点。以下设 \(H\le 2L^7\)。

令 \(y=X^\delta\)。由均值定理，\((X+H)^\delta-X^\delta\ll_\delta HX^{\delta-1}=o(1)\)，所以从 \(y\) 改为 \(N^\delta\) 至多越过一个素数 \(\ell\)。变化只出现在 \(\ell\mid N-p\) 的项上，每个 \(N\) 至多改动 \(O(X^{1-\delta})\) 项，最终无权计数的误差为 \(O(X^{1-\delta})=o(X/L^2)\)。

取 \(b=R_y f\) 或 \(b=R_y\)，令
\[
B_b(t)=\sum_{1\le n\le t}b(n),\qquad
G_b(\alpha)=\sum_{n\ge1}b(n)e^{-n/X}e(n\alpha).
\]
两种 \(b\) 均满足 \(\|G_b\|_2^2\ll_\delta X/L\)，且 \(|B_b(N-1)|\ll_\delta X/L\)。为此，若 \(t\ge y\)，将 \(n>1\) 按最大素因子 \(p>y\) 写成 \(n=mp\)，舍去 \(p\) 最大的条件。由 \(\pi(t/m)\ll(t/m)/\log y\) 及 Mertens 乘积，
\[
\sum_{n\le t}R_y(n)
 \ll 1+\frac{t}{\log y}\sum_{\substack{m\le t/y\\P^-(m)>y}}\frac1m
 \ll 1+\frac{t\log(2t)}{(\log y)^2}.
\]
当 \(t<y\) 时计数为 \(1\)。在 \(X,2X,4X,\ldots\) 上使用此界，指数权和 Parseval 即给所述平方范数。

### 5.2 Farey 单元上的素数误差及短窗投影

令 \(Q=\max(4,\lfloor\sqrt H\rfloor)\)，取阶 \(Q\) 的 Farey 分割。单元 \(\mathcal I(q,a)\) 以既约分数 \(a/q\) 为中心，两侧由相邻分数与 \(a/q\) 的中介分数确定。对每侧的半径，均有 \((2qQ)^{-1}\le r\le(qQ)^{-1}\)，故长度 \(\asymp H^{-1}\) 的区间至多交到常数个单元。取
\[
 S_X(\alpha)=\sum_{n\ge1}\Lambda(n)e^{-n/X}e(n\alpha),\qquad
 V_X(\beta)=\sum_{n\ge1}e^{-n/X}e(n\beta).
\]
在 \(\alpha=a/q+\beta\in\mathcal I(q,a)\) 上置
\(\mathcal M(\alpha)=\mu(q)V_X(\beta)/\varphi(q)\)，\(E(\alpha)=S_X(\alpha)-\mathcal M(\alpha)\)。
令 \(z=X^{-1}-2\pi i\beta\)，则 \(V_X(\beta)=(e^z-1)^{-1}=z^{-1}+O(1)\) 在这些单元上一致成立。对单位类展开加法字符，系数为
\(\varphi(q)^{-1}\sum_{r\bmod q}^{*} e(ar/q)\overline{\chi(r)}\)。
由特征 Parseval，全部系数的平方和为 \(1\)，主特征系数为 \(\mu(q)/\varphi(q)\)。模 \(q\) 的非单位项来自底素数整除 \(q\) 的素数幂，总贡献 \(O(L\log(2q))\)。因此逐特征使用 Languasco–Perelli 1996 §5 式 (25) 的 GRH 均方，再用 Cauchy–Schwarz，得到
\[
 \int_{\mathcal I(q,a)}|E(\alpha)|^2\,d\alpha
 \ll \varphi(q)\frac{XL^2}{qQ}.
 \tag{5.1a}
\]
由 \(\varphi(q)\le q\)，(5.1a) 给出每个单元的一致上界 \(XL^2/Q\)。指数平滑同时放在两个因子上，系数的共同因子恰为 \(e^{-N/X}\)，所以这里直接适用原式 (25)。[Languasco–Perelli，Mathematika 43 (1996)，§5](https://www.research.unipd.it/retrieve/e14fb267-6015-3de1-e053-1705fe0ac030/%5B3%5D.pdf)

令 \(\mathcal E_b(N)=e^{N/X}\int_{\mathbb T}E(\alpha)G_b(\alpha)e(-N\alpha)\,d\alpha\)。将圆周等分为长度 \(\asymp H^{-1}\) 的小格 \(I_j\)，每格由 (5.1a) 得 \(\int_{I_j}|E|^2\ll XL^2/Q\)。对 \(D(\alpha)=\sum_{N\in[X,X+H]}d_Ne(-N\alpha)\)，先移去最低频率，再用微积分及 Parseval，
\[
\begin{aligned}
 \sum_j\sup_{I_j}|D|^2
 &\ll H\|D\|_2^2+\int_{\mathbb T}|(|D|^2)'|
 \ll H\sum_N|d_N|^2 .
\end{aligned}
\]
其中最后一步用移频后最高频率 \(O(H)\) 和 Cauchy–Schwarz；移频保持 \(|D|^2\) 及其导数。对 \((\mathcal E_b(N))_N\) 作 \(\ell^2\) 对偶，把有界因子 \(e^{N/X}\) 并入 \(d_N\)。由积分 Cauchy–Schwarz，
\[
 \sum_{N\in[X,X+H]}|\mathcal E_b(N)|^2
 \ll \|G_b\|_2^2\left(\frac{XL^2}{Q}\right)H
 \ll_\delta X^2\sqrt H\,L .
 \tag{5.1}
\]
这里 \(Q\asymp\sqrt H\)。

### 5.3 中心弧的粗糙主项

定义
\[
 \mathfrak S_2(N;Q)=\sum_{q\le Q}\frac{\mu(q)^2 c_q(N)}{\varphi(q)^2},
 \qquad
 \mathcal R_b(N)=\sum_{n<N}\Lambda(n)b(N-n).
\]
取 \(W=L^{12}\)。在每个单元保留 \(|\beta|\le W/X\)，此范围在每个单元内，因为 \(Q^2W=o(X)\)。由 \(|V_X(\beta)|\ll\min(X,|\beta|^{-1})\)，删去部分的 \(\mathcal M\) 总平方范数至多
\[
 \ll\frac XW\sum_{q\le Q}\frac{\mu(q)^2}{\varphi(q)}
 \ll \frac{X\log(2Q)}W .
\]
与 \(G_b\) 用 Cauchy–Schwarz，点态误差 \(\ll_\delta X\sqrt{\log(2Q)/(WL)}\)。

在中心弧上 \(q\le Q<y\)，故 \(b(n)\ne0\) 蕴含 \((n,q)=1\)。用引理 4.2 的最大素因子分组及其中引用的平方根级前缀 (P1.2a)，带符号和无符号情形的非主特征同时满足
\[
 \left|\sum_{n\le t}b(n)\chi(n)\right|
 \ll 1+\sum_{m\le t/y}\sqrt{t/m}\,\log^2(2qt)
 \ll 1+\frac{t}{\sqrt y}\log^2(2qt).
 \tag{5.2}
\]
先将光滑序列截到 \(n\le XL^2\)（指数尾任意幂小），再对 \(e^{-n/X}e(n\beta)\) 作 Abel 求和。由 (5.2)，\(|\beta|\le W/X\) 上的每个非主特征扭曲和均为 \(O(Xy^{-1/2}L^{O(1)})\)。加法字符展开的系数绝对质量至多 \(\sqrt{\varphi(q)}\)。因此 \(G_b(a/q+\beta)\) 的主部分为 \(\mu(q)G_b(\beta)/\varphi(q)\)，其余部分乘 \(\mathcal M\) 并在所有中心弧上积分后的误差为 \(O(Xy^{-1/2}L^{O(1)})\)，可用 \(Q,W\) 都为固定对数幂和 \(\int_{|\beta|\le W/X}|V_X(\beta)|\,d\beta\ll\log(2W)\) 直接求和。

把共同积分 \(\int_{|\beta|\le W/X}V_X(\beta)G_b(\beta)e(-N\beta)\,d\beta\) 补成整圆，则误差至多 \(O_\delta(X/\sqrt{WL})\) 乘 \(\sum_{q\le Q}\mu(q)^2/\varphi(q)\)。整圆积分由卷积等于 \(e^{-N/X}B_b(N-1)\)，而 \(c_q(-N)=c_q(N)\)。合并各项得到
\[
 \mathcal R_b(N)
   =\mathfrak S_2(N;Q)B_b(N-1)+\mathcal E_b(N)+O_\delta(XL^{-3}).
 \tag{5.3}
\]
上式及 (5.1) 同时适用于带符号与无符号两种序列。

### 5.4 奇异级数的窗内平均尾

对于平方自由 \(q\)，取 \(d=(q,N)\)、\(q=dk\)。由 Ramanujan 和的乘法性，\(|c_q(N)|=\varphi(d)\)，故
\[
 \left|\mathfrak S_2(N)-\mathfrak S_2(N;Q)\right|
 \le\sum_{d\mid N}\frac{\mu(d)^2}{\varphi(d)}
                \sum_{k>Q/d}\frac1{\varphi(k)^2}.
\]
这也给出每个 \(N\ge1\) 的绝对收敛。窗内 \(d\) 的倍数至多 \(H/d+1\)，且 \(d\le 2X\)。因此
\[
 \frac1H\sum_{N\in[X,X+H]}
 \left|\mathfrak S_2(N)-\mathfrak S_2(N;Q)\right|
 \ll \frac{\log(2Q)}{Q}+\frac LH .
 \tag{5.4}
\]
令 \(F(t)=\sum_{k>t}\varphi(k)^{-2}\)（\(t\ge0\)）。写 \((k/\varphi(k))^2=\sum_{d\mid k}g(d)\)，其中 \(g\) 乘法、支撑在平方自由整数上，且 \(g(p)=(1-1/p)^{-2}-1=O(1/p)\)。于是 \(\sum_d g(d)/d<\infty\)，故
\[
\sum_{k\le V}(k/\varphi(k))^2\le V\sum_{d\ge1}g(d)/d\ll V.
\]
在倍增区间上求和给出 \(F(t)\ll(1+t)^{-1}\)。同理，利用 \(k/\varphi(k)\le(k/\varphi(k))^2\) 作倍增求和，有 \(\sum_{d\le V}1/\varphi(d)\ll\log(2V)\) 与 \(\sum_{d>V}1/(d\varphi(d))\ll 1/V\)（\(V\ge1\)）。因此，倍数主项 \(1/d\) 在 \(d\le Q\) 上给出
\[
\sum_{d\le Q}\frac{\mu(d)^2}{d\varphi(d)}F(Q/d)
\ll \frac1Q\sum_{d\le Q}\frac1{\varphi(d)}\ll \frac{\log(2Q)}Q .
\]
在 \(d>Q\) 上，\(F(Q/d)\ll1\) 给出 \(O(1/Q)\)。倍数计数中的端点误差 \(1/H\) 由 \(F(Q/d)\ll1\) 及 \(\sum_{d\le2X}1/\varphi(d)\ll L\) 控制。这就得到 (5.4)。欧拉乘积给出
\[
 \mathfrak S_2(N)=
 \begin{cases}
 \displaystyle 2\prod_{p>2}(1-(p-1)^{-2})
           \prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2},&2\mid N,\\[3pt]
 0,&2\nmid N.
 \end{cases}
\]
故偶数处有统一正下界，且全部 \(N\) 处 \(\mathfrak S_2(N)\ll\log\log(3N)\)。上界可将有限乘积中的 \(p\) 以 \(\log(3N)\) 为界拆开，小素数用 Mertens 乘积，大素数的倒数和由 \(\sum_{p\mid N}\log p\le\log N\) 控制。

### 5.5 例外数、去对数权及与 Paper 4 的关系

由 (5.1)，对任意 \(\eta>0\)，\(|\mathcal E_b(N)|>\eta X/L\) 的点数为 \(O_\delta(\eta^{-2}\sqrt H\,L^3)\)。取 \(\eta=(L^3/\sqrt H)^{1/4}\)，则 \(\eta\to0\) 且该点数为 \(o_\delta(H)\)。再用 (5.4) 排除一个共同的 \(o(H)\) 异常集，使截断级数与全级数之差为 \(o(1)\)。例如可取 (5.4) 右界的平方根为尾差阈值。由于 \(|B_b(N-1)|\ll_\delta X/L\)，(5.3) 在所余各点化为
\[
 \mathcal R_b(N)=\mathfrak S_2(N)B_b(N-1)+o_\delta(X/L),
 \tag{5.5}
\]
且每一步均在窗的位置上一致。

对 \(b=R_y f\)，Lachand–Tenenbaum 定理 1.1 式 (1.3)（\(f=\mu\) 时为 (1.4)）给出
\[
 B_{R_y f}(N-1)
 =-\rho_{\rm D}(1/\delta-1)\frac{N}{\log N}
       +O_\delta(X/L^2).
\]
确切地，令 \(x=N-1\)、\(u=\log x/\log y\)，公式为
\((x\rho_{\rm D}'(u)+y)/\log y+O(x|\rho_{\rm D}'(u)|\log(u+1)/(\log y)^2)\)，再用 \(u\rho_{\rm D}'(u)=-\rho_{\rm D}(u-1)\)、\(u=1/\delta+O(H/(XL)+1/(XL))\) 和 \(\rho_{\rm D}\) 的局部 Lipschitz 性。两种 \(f\) 均符合该文的 Euler 乘积与绝对值级数条件。其 Dirichlet 级数分别为 \(1/\zeta(s)\)、\(\zeta(2s)/\zeta(s)\)，绝对值级数分别为 \(\zeta(s)/\zeta(2s)\)、\(\zeta(s)\)，多余因子皆在 \(\Re s>1/2\) 绝对收敛。乘上 \(\mathfrak S_2(N)\ll\log\log(3N)\) 后的误差仍为 \(o_\delta(X/L)\)。[Lachand–Tenenbaum，定理 1.1](https://tenenb.perso.math.cnrs.fr/PPP/note-som-crib.pdf)

从 \(\mathcal R_b(N)\) 删去指数至少为 \(2\) 的素数幂，误差 \(O(\sqrt X L^2)\)。在 \(p\le X/L^4\) 的部分，无权和与除以 \(\log N\) 后的加权和均 \(O(X/L^4)\)。其余 \(p<N\) 有 \(|1/\log p-1/\log N|\ll (\log L)/L^2\)。在 (5.5) 的共同好点上，无符号版本给 \(\mathcal R_{R_y}(N)\ll_\delta X\log L/L\)，所以用 \(1/\log N\) 代替逐素数的 \(1/\log p\) 只产生 \(O_\delta(X(\log L)^2/L^3)=o(X/L^2)\)。这就给出冻结后的无权渐近。再恢复 \(y=N^\delta\) 并合并子窗，得到定理 3。∎

Paper 4 的 Theorem 1.4 在无条件的倍长区间总量上给出 Dickman 负偏。定理 3 在 Dirichlet GRH 下解析出每个所述短窗内几乎所有偶数的逐点主项及其 \(\mathfrak S_2(N)\) 因子。定理 1（构想 #8）处理尖锐 Möbius 方盒的单端 \(L^\infty\) 界，在 \(\gamma=1/3\) 达到 \(b(1/3)=2/3\)，并导出固定幂窗的卷积例外集估计。定理 3 的 \(H/L^6\to\infty\) 直接来自素数侧的 (5.1) 与粗糙序列平方范数。

## 6. 定理 4 的证明

本节取 \(L=\log N\)，\(N\ge3\)。区间长度用实长度计，端点按指定的开闭规则取整数，且总和只取 \(1\le n<N\)。写 \(r\ge1\)、\(a\in\mathbb Z\)、\(I\subset[1,N]\)、\(|I|=H\)，假设 \(Nr/H\le L^B\)。因而 \(r\le L^B\)，且 \(H/\varphi(r)\ge H/r\ge NL^{-B}\)。令 \(R_y(v)=\mathbf1_{P^-(v)>y}\)，其中 \(P^-(1)=\infty\)。点值权的范数为 \(\|w\|_{\mathrm{BV}(I)}=\sup_I|w|+\operatorname{Var}_I(w)\)。

对 \(f\in\{\mu,\lambda\}\)，\(y=1\) 或 \(y=\exp(L^{\alpha_0})\)、\(0<\alpha_0<1/2\)，所证素数界分别为
\[
 \left|\sum_{\substack{p\in I,\ p<N\\p\equiv a\pmod r}}
      f(N-p)R_y(N-p)w(p)\right|
 \ll_{B,\alpha_0,\epsilon}\|w\|_{\mathrm{BV}(I)}
 \frac{H}{\varphi(r)L}
 \begin{cases}
 L^{-1/2+\epsilon},&y=1,\\
 (\log y)^{-1}L^{-(1/2-\alpha_0)+\epsilon},&y=\exp(L^{\alpha_0}).
 \end{cases}
\]
加权素数幂版本以 \(\Lambda(n)\) 代替素数指示，右端乘 \(L\)。另有
\[
 \left|\sum_{\substack{n\in I,\ 1\le n<N\\ n\equiv a\pmod r}}\mu(n)\mu(N-n)w(n)\right|
 \ll_{B,\epsilon}\|w\|_{\mathrm{BV}(I)}\frac Hr L^{-1+\epsilon}.
\]
在素数命题的非约化类中，若 \(d=(a,r)>1\) 有至少两个素因子，则没有素数幂。若 \(d\) 为 \(p\) 的幂，则任何承载 \(\Lambda\) 的整数都只能是 \(p^j\)，总 \(\Lambda\) 权至多 \(L\)。素数和只可能含 \(p=d\) 这一项。以下素数证明取 \((a,r)=1\)，包括 \(r=1\) 的单元素单位群。

### 6.1 行列式命题的两处修改

采用 Paper 4 的 Proposition `prop:history`、Lemma `lem:rough-shift` 及其符号。要得到 (L.1) 的任意精度 \(S_0>0\)，固定 \(D_*=B+S_0+6\)。用于 (L.2) 时可取 \(S_0=2\)。在行列式命题中允许 \(Q/(4L^{D_*})\le X_b=MB_0\le Q\)，并把第一系数改为
\[
 \alpha_m=\mu(m)R_z(m)\mathbf1_{(m,N)=1}m^{it_0}\chi_*(m)w_m(m),
 \qquad \chi_*\pmod\ell,\quad 1\le\ell\le L^B.
\]
这里 \(|t_0|\le N^K\)，\(\|w_m\|_{\rm BV}\ll1\)，第二系数 \(\beta_n\) 有原命题的 \(O(L^C)\) 界和单位支撑。标签 \(A\) 从 \(k\) 个分离的活跃块中各取一个素数相乘，\(\eta_Y\) 是支撑于 \([Y,4Y]\) 的二进分割权。记 \(\mathcal V=\prod_i\sum_{p\in\mathcal P_i}1/p\asymp_k1\)，则平方型为
\[
\mathcal R_Y=\mathcal V^{-2}\sum_{q_0\in\mathbb Z}
\left|\sum_{mn+Aq_0=Q}\eta_Y(A)\alpha_m\beta_n\right|^2.
\]
仍有 \(\mathcal R_Y\ll_{B,S_0,E,K}X_bY L^{-E}\)。其余固定参数的依赖与原命题相同。下面按原证明所用的输入验证两处修改。

* 主弧的字符能量 `eq:major-character-energy` 只使用系数界和 \(X_b\le Q\)，而模 \(Qq_\parallel\ge Q\) 中每类只有 \(O(1)\) 个盒内乘积。非异常字符的节省来自标签素数和，标签系数没有变化。异常字符时，对 \(m\) 的 Paper 4 粗糙移线中的模数至多 \(N B_{\rm arc}^2\ell\)，其中 \(B_{\rm arc}=L^{A_0}\) 是原文主弧参数。这个模数低于 \(N^2\)（\(N\) 充分大），附加频率的高度也仍为 \(N^{O(1)}\)。`lem:rough-shift` 给出任意固定的对数幂节省，配合其余主弧因子闭合。连续核的导数估计仍使用 \(X_b/Q\le1\)。
* 次弧对两系数只用绝对值、盒支撑、模 \(Q\) 的单位支撑及第一系数的 \(z\)-粗糙性。共享标签误差、根点计数及格点图的指数比较仍有 \(X_b=N^{1-o(1)}\)，两盒边仍至少为 \(N^\delta\)。根点换坐标中（原文 `eq:root-matrix` 后的短边优先化），设 \(D_{\rm aux}\) 为辅助素数积的二进尺度，则
  \[
  u_0=Q/(xy)\ll {Q\over D_{\rm aux}YX_b}
                   \ll {L^{D_*}\over D_{\rm aux}Y}=o(1).
  \]
  因而仍有两个换坐标分支，归一化后边界保持有界斜率。后续路径位置边界的导数预算只需 \(N^{o(1)}\)，原 `eq:config-budget` 及一阶步长、返回步、谱插值估计保持原值。

原 `eq:box-cauchy` 因而给出每盒每尺度每个相位的 \(O_{B,E,K}(\sqrt{QX_b}L^{-E/2})\)。应用时的等差条件有下述精确分解。对于
\(mn\equiv b\pmod\ell\)，其中 \(\ell\le L^B<z\)，第一因子 \(m\) 自动与 \(\ell\) 互素。先将第二因子分入 \(n\equiv c\pmod\ell\) 的类。若 \(g=(c,\ell)\ne(b,\ell)\)，该分支为空。否则
\[
 mn\equiv b\pmod\ell
 \quad\Longleftrightarrow\quad
 m\equiv(b/g)(c/g)^{-1}\pmod{\ell/g}.
\]
模 \(1\) 的条件理解为恒真。对右式作字符正交，其系数的绝对值和为 \(1\)。将 \(n\equiv c\pmod\ell\) 放进第二系数。这样行列式估计至多付出 \(\ell\le L^B\)。区间条件与这一分解独立。采用原文 `eq:prime-box-perron` 的两条半整数端点，在产品盒上以 \(c_0=L^{-1}\)、高度 \(N^4\) 分离。对整数乘积的点值误差为 \(O(N^{-3})\)，分离权的绝对积分为 \(O(L)\)。这也适用于取反射区间后的产品条件。

### 6.2 局部筛与两个类型的误差

以下各估计对任意子区间 \(J\subset I\) 使用原 \(H\) 作统一上界，无须对 \(J\) 再假定尺度条件。两端裁到 \(n,N-n\ge N/L^{D_*}\)。整数相关的丢弃代价为 \(O(NL^{-D_*}+1)\)，素数幂相关为 \(O(NL^{1-D_*}+L)\)。两者分别比所需的 \(H/r\) 与 \(H/\varphi(r)\) 尺度多省至少两个 \(L\) 的幂。素数幂相关还剔除底数 \(p\mid N\) 的幂，代价 \(O(L\omega(N))=O(L^2)\)，以及底数 \(p\le z\) 的幂，代价 \(O(Lz)\)。

设 \(k\) 为少量但固定的活跃块数，\(0<\alpha<\beta<1/2\)，取
\[
 b_0=\left\lfloor\frac{(\beta-\alpha)\log L}{\log2}\right\rfloor,
 \qquad
 h_j=2^{j-1}L^\alpha,\qquad
 \mathcal P_j^0=\{e^{h_j}<p\le e^{2h_j}:p\text{ 素},\ p\nmid Nr\}.
\]
取第一批 \(3k\) 个命中，活跃编号在这批命中的第 \(1,4,\ldots,3k-2\) 位，与 Paper 4 `eq:pattern-family` 同。\(p\mid Nr\) 的剔除改变各块倒数质量至多 \(O_B(Le^{-h_j})\)，因此对任意固定 \(D\)，每块无命中乘积仍为 \(1/2+O_{B,D}(L^{-D})\)，此处整数筛概率用 \(1/p\)，素数筛概率用 \(1/(p-1)\)。至少 \(3k\) 块命中的指示记作 \(T(v)\)，其补记为 \(E(v)=1-T(v)\)。本节只在 \(N\) 大至 \(b_0\ge3k\)、\(L^B<e^{L^\alpha}\) 后使用这些模式。

对素数相关，先在 \((n,N)=1\) 的部分观察 \(V=N-n\)。若 \(p\le y\)、\(p\mid r\)、\(p\mid N-a\)，则粗糙条件在原级数上处处为零。对其余类，必须剔除的事件是 \(n\equiv N\pmod p\)，其中 \(p\nmid Nr\)，来自 \(p\le y\) 或选定的活跃范围。对这类不同素数的积 \(d\)，CRT 把事件与 \(n\equiv a\pmod r\) 合成唯一约化类模 \(rd\)。Paper 4 `lem:prime-characters` 对两端点相减给出
\[
 \sum_{\substack{n\in J\\n\equiv a\ (r),\ n\equiv N\ (d)}}\Lambda(n)
 =\frac{|J|}{\varphi(r)\varphi(d)}+O_B(N^{3/4}L^{O(1)}).
\]
变更开闭端点只影响 \(O(L)\)。为上界可在这一计数中直接去掉 \((n,N)=1\) 的限制，保留所有非负项。

对二元整数筛，每个选定 \(p\nmid Nr\) 的禁止值是 \(0,N\pmod p\)，两值不同。若对应素数积为 \(d\)，相应 CRT 计数为
\[
 \frac{|J|}{r}\frac{2^{\omega(d)}}d+O(2^{\omega(d)}).
\]
在两个筛中，每个事件的概率分别为 \(1/(p-1)\) 和 \(2/p\)，总和 \(O_B(\log L)\)。取相邻奇偶 Bonferroni 阶数 \(s,s+1\asymp C_D\log L\)，乘积概率模型的截断误差至多 \(S^{s+1}/(s+1)!\)，\(S\) 为事件概率之和，因 \(m!\ge(m/e)^m\) 而可令其为 \(O_D(L^{-D})\)。所有截断模数和项数均为 \(N^{o(1)}\)，因为最大筛素数为 \(\exp(L^\beta)\)，且每个模数由至多 \(O_D(\log L)\) 个素数组成。故总计数误差在素数筛为 \(N^{3/4+o(1)}+O_D((H/\varphi(r))L^{-D})\)，在整数筛为 \(N^{o(1)}+O_D((H/r)L^{-D})\)。

定义局部粗糙密度
\[
 \Delta_{N,r,a}(y)=
 \mathbf1_{\nexists\,p\le y:\ p\mid r,\ p\mid N-a}
 \prod_{\substack{p\le y\\p\nmid Nr}}\left(1-\frac1{p-1}\right).
\]
这里 \(p\) 均为素数，\(y=1\) 时空积为 \(1\)。若 \(y\ge2\) 且 \(N\) 为奇数，则 \(R_y(N-n)=1\) 的素数幂只可能是 \(2^j\)，代价 \(O(L)\)，素数和至多一项。当 \(y>1\) 且 \(N\) 为偶数时，\(p=2\) 从乘积中剔除，Paper 4 Sec. `sec:prime` 的 Mertens 乘积估计改用 \(Nr\) 即得
\[
 \Delta_{N,r,a}(y)\ll_B \log(2L)/\log y.
\]
具体地，全体奇素数的乘积为 \(\asymp1/\log y\)，移除 \(p\mid Nr, 3\le p\le L\) 的逆乘积为 \(O(\log(2L))\)。其余 \(p\mid Nr\) 最多 \(O_B(L/\log L)\) 个，每因子的对数为 \(O(1/L)\)。在固定 \(0<\alpha_0<1/2\) 的粗糙分支 \(y=\exp(L^{\alpha_0})>1\) 中，若 \(N=\prod_{p\le t}p\) 且没有强制零因子，则 \(L\sim t\)，从而对充分大的 \(N\) 有 \(y\ge t\)；去掉 \(p\mid r, p>t\) 的额外因子改变乘积 \(1+O_B(1/t)\)，所以该密度为 \((1+o_{B,\alpha_0}(1))\log L/\log y\)。此外若 \(p^2\mid(N-a,r)\)，Möbius 端在该级数上恒为零，无需筛估计。

若 \(E(V)=1\)，将命中块补入一个大小 \(3k-1\) 的允许集。对其余块用上述单端筛，得素数幂异常质量
\[
 \ll \frac{H}{\varphi(r)}\Delta_{N,r,a}(y)2^{-b_0}(1+\log L)^{3k-1}
       +O_{B,D}\bigl((H/\varphi(r))L^{-D}\bigr).
\]
这里和下式已增大 Bonferroni 精度以吸收允许集的个数。若 \(E(n)E(V)=1\)，给两端分别作允许集，对至少 \(b_0-2(3k-1)\) 个两端都未允许的块作双端筛。因为 \(1-2/p\le(1-1/p)^2\)，得到双端整数异常质量
\[
 \ll \frac Hr\,2^{-2b_0}(1+\log L)^{6k-2}+O_{B,D}((H/r)L^{-D}).
\]

典型部分用两条精确的乘法卷积恒等式。写 \(\nu=\mu R_z,\ \Lambda_z=\Lambda R_z,\ \ell_z(n)=R_z(n)\log n\)。由 \(\nu*R_z=\delta_1,\ \Lambda_z*R_z=\ell_z\)，按 (4.4) 的分拆方式得 Paper 4 的 `eq:prime-vaughan`，其中 \(u=v=N^{1/50}\)。
\[
\Lambda_z=(\Lambda_z)_{\le v}+\nu_{\le u}*\ell_z
-(\nu_{\le u}*(\Lambda_z)_{\le v})*R_z+\nu_{>u}*((\Lambda_z)_{>v}*R_z).
\]
Chowla 切片取 \(W=Q^{1/100}\)，\(a_0=\nu_{\le W^2}\)，\(b_0'=\nu_{>W^2}\)，\(f_z(s)=\mu(s)\mathbf1_{P^+(s)\le z}\mathbf1_{s\le W}\)，约定 \(P^+(1)=1\)。因 \(z\)-光滑部分和 \(z\)-粗糙部分的乘法分解唯一，\(\nu*f_z\) 是 \(\mu\) 在光滑部分不超过 \(W\) 的限制。由 \((a_0+b_0')*(a_0+b_0')*R_z=\nu\) 及 \((a_0+b_0')*R_z=\delta_1\)，得 Paper 4 的 `eq:chowla-convolution`。
\[
\nu*f_z=2a_0*f_z-(a_0*a_0*f_z)*R_z+b_0'*(b_0'*R_z*f_z).
\]
直接项的支撑分别为 \(n\le N^{1/50}\) 与 \(U\le Q^{3/100}\)，均在裁剪区外。Chowla 的光滑部分截断以 \(h=1/\log z\) 作 Rankin 上界，舍弃点至多 \(QW^{-h}\prod_{p\le z}(1-p^{-1+h})^{-1}\ll QL^{O(1)}\exp(-cL^{1-\zeta})\)，因为每个光滑除数 \(s>W\) 至多有 \(Q/s\) 个倍数，且 \(p^h\le e\)。在素数情形，先在原单位支撑上把 \(R_y(V)\) 写成避开 \(p\le y,\ p\nmid N\) 的条件，再保留此写法而放宽粗糙变量的单位掩码。Chowla 反射侧的 \((V,g)=1\) 掩码同样保留。对两个 Type I，放宽所添的点必须有粗糙变量的素因子 \(p>z\) 同时整除 \(N\)。固定小因子 \(d\)，这类点至多 \(Q/(dp)+1\)，总加权代价为 \(O((Q/z+Q^\kappa)L^{O(1)})\)，其中素数情形 \(Q=N,\ \kappa=1/25\)，Chowla 中 \(\kappa=1/20\)。

逐模式展开命中条件，带符号排除积至多 \(2^{3k}\) 个。两个 Type I 筛都取阶数 \(s\asymp C_S\log L\)，边界除数倒数和至多 \((\sum_{p\le z}p^{-1})^{s+1}/(s+1)!\)，保留倒数和至多 \(\prod_{p\le z}(1+1/p)=L^{O(1)}\)。先截断粗糙侧，保留真实的有界反射侧权。接着截断反射侧，保持 \(d_0\mid h\) 的粗糙侧条件。若同时有反射除数 \(d_V\mid Q-dh\)，则 \((dd_0,d_V)=1\)，因为 \(d_V\) 的素因子均避开 \(N\)。所以在粗糙侧 \(h=d_0t\) 上，第二段计数至多 \(Q/(dd_0d_V)+1\)。所有除数至多 \(Z=z^{s+1}=N^{o(1)}\)。主计数项乘边界倒数和，四舍五入误差为 \(O(Q^\kappa Z^2L^{O(1)})\)。于是每段筛的误差可取 \(O_{B,S}(QL^{-S})\)。每个绝对误差可先在全区间上支付，增加固定精度吸收局部尺度损失。

保留的 Type I 项中，原文的两个 CRT 模数为粗糙侧 \(dd_0\) 与反射侧 \(d_V\)，Chowla 中还可能有来自 \((V,g)=1\) 的除数 \(e\mid g\)。追加原级数或切片级数后，仍是一类或空类，模数为原模数与附加模数之最小公倍数，至多扩大 \(L^B\) 倍。对 \(\mu\) 用 Paper 4 `lem:progressions` 的全剩余类估计，对 \(\lambda\) 用 `eq:prime-liouville-series` 后的同一估计。截取前缀之差处理任意区间。每个项为 \(O_\xi(N^{1/2+\xi})\)，常数对应一个固定的多项式模数上界。在 Chowla 的切片中 \(N\) 可换成 \(Q=N/g=N^{1-o(1)}\)。对 \(\log h\) 的权用 Abel 求和多付 \(O(L)\)。素数 Vaughan 的 \(dd_0\) 中基底 \(d\le N^{1/25}\)，筛除数有 \(N^{o(1)}\) 种，保留带系数的总项数至多 \(N^{1/25+o(1)}\)。Chowla 中 \(q_{\rm I}\le Q^{1/20}\)，筛除数和 \(g^{O(1)}\) 都为 \(Q^{o(1)}\)，总项数 \(Q^{1/20+o(1)}\)。取 \(\xi=1/10\) 得素数 \(N^{16/25+o(1)}\)、Chowla \(Q^{13/20+o(1)}\) 的绝对误差。每个模式的剩余 Type I 误差为 \(O_{B,S}(N L^{-S})\)，Chowla 的相应式为 \(O_{B,S}(Q L^{-S})\)，任意固定 \(S\)。

保留的 Type II 盒分别使用素数两边至少 \(N^{1/50}\) 和 Chowla 两边至少 \(N^{1/200}\) 的原文切分。活跃平方删去的绝对代价是 \(O(X_bL^{2C}\sum_{p\text{ 活跃}}p^{-2})\)，因为固定粗糙的 \(m\) 后，\(p^2\mid Q-mn\) 在长为 \(B_0\) 的第二边占一个类，且 \(p^2\ll B_0\)。这在全盒上计数，故也控制局部子集。对其余项令 \(\phi^-\) 为模式中去掉活跃命中条件的指示，写
\[
c(q)=\frac{f(q)\phi^-(q)D(q)}
           {\prod_i(1+\omega_{\mathcal P_i}(q))},\qquad
D(q)=
\begin{cases}
R_y(q),&\text{素数相关},\\
\mathbf1_{(q,g)=1},&\text{Chowla 切片，此时 } f=\mu.
\end{cases}
\]
移除标签 \(A\mid V=Q-mn\) 所含的每个活跃素数后，\(\phi^-\) 和 \(D\) 不变，\(f(V)=(-1)^k f(V/A)\)。去掉活跃平方后，对每个合格 \(A\)，分母等于标签选择总数 \(\prod_i\omega_{\mathcal P_i}(V)\)。因此带符号的模式权恰为 \((-1)^k\sum_{A\mid V} c(V/A)\)。若任一活跃集合漏空，则双方都为零。重新加入活跃平方点到标签展开式时，\(1+\omega_{\mathcal P_i}(V/A)\ge\omega_{\mathcal P_i}(V)\)，故展开式绝对值仍至多 \(1\)，误差由同一个计数控制。

Type II 的 AP 条件按 §6.1 分入第二因子的类并对第一因子施加特征。窗口由同一 Perron 积分分离。盒、标签尺度、模式和积分总损耗 \(O(L^5)\)，再加 \(L^B\) 个 AP 分支。取行列式精度 \(E=2(S+B+10)\)。素数情形可取 \(C=2\)。Chowla 截断第二系数取 \(C=S+B+12\)，按 \(QL^{4-C}\) 支付截断误差，因为 \(|\mathcal B(n)|\le\tau(n)\) 且 \(\sum_{n\le Q}\tau(n)^2/n\ll L^4\)。每个切片的整个典型相关因而为 \(O_{B,S}(Q L^{-S})\)，素数命题用 \(Q=N\)。

为固定行列式命题的各精度，取 \(E_0=E+4C+10\)、\(G=E_0+5\)、\(A_0=\lceil G+\beta+5\rceil\)、\(k=\lceil2(G+4)/\jmath\rceil\)。辅助样本数 \(J_{\rm hist}=\lfloor L^\jmath\rfloor\)，历史次数 \(H_{\rm hist}=\lceil L^\varrho/2\rceil\)，并取 \(c_*=2k+3A_0+10\)、\(C_0=2(c_*+E_0+5)\)。于是 \(\jmath k/2>G+3\)、\(A_0\ge G+\beta+4\)、\(G>E_0+3\)、\(C_0/2>c_*+E_0+3\)。取 \(k\) 后固定各筛的截断精度，最后令 \(N\) 大到 \(b_0\ge3k\)。

### 6.3 素数相关的结论

在不粗糙的情形记 \(\alpha_0=0,y=1\)，其余按定理取 \(y\)。可将 \(\epsilon\) 缩到 \(0<\epsilon<1/2-\alpha_0\)。取 \(e_0=\min(\epsilon/4,1/10)\)，并设
\[
 \alpha=\alpha_0+e_0/4,\quad \jmath=e_0/4,\quad
 \beta=1/2-e_0,\quad \varrho=1/2-e_0/2,\quad
 \zeta=(1+\beta)/2,\quad z=\exp(L^\zeta).
\]
核对得 \(0<\alpha<\beta<\zeta<1\)，\(\varrho-(\beta+\jmath)=e_0/4\)，\(1-(\varrho+\beta+\jmath)=5e_0/4\)，且 \(\beta-\alpha=1/2-\alpha_0-5e_0/4\)。\(2^{-b_0}\le2L^{-(\beta-\alpha)}\)，固定次 \(\log L\) 的幂可由 \(\epsilon-5e_0/4>0\) 吸收。令内部精度 \(S\ge B+S_0+6\)，异常筛精度也取至少 \(S+2\)。异常质量、典型误差与裁剪代价合起来给出 (L.1)，其中定理所写任意 \(S\) 此处记为 \(S_0\)。具体地，异常项保留精确的 \(\Delta_{N,r,a}(y)\)。对于粗糙情形，统一估计它时多出的 \(\log(2L)\) 同样由该严格余量吸收。

粗糙 \(\lambda\) 也可直接由粗糙 \(\mu\) 得到，因为两者仅在含平方素因子时不同。在粗糙支撑上这种素因子大于 \(y\)。加权差至多
\[
 L\sum_{y<p\le\sqrt N}(N/p^2+1)\ll L(N/y+\sqrt N),
\]
小于 \( (H/\varphi(r))L^{-D}\) 的任何固定精度。去掉高次素数幂的总 \(\Lambda\) 权为 \(O(\sqrt N L^2)\)。在保留区间 \(n\ge N/L^{D_*}\)，单调因子 \(1/\log n\) 的上确界与全变差之和为 \(O_B(L^{-1})\)。有限 Abel 求和因此将 \(\Lambda\) 的区间界除以 \(L\)，同时允许任意复数点值权。被剪去的实际素数项直接用 \(O(NL^{-D_*}+1)\|w\|_\infty\) 计数。所有有限小 \(N\) 情形由平凡界增加常数覆盖。

### 6.4 二元 Chowla 的合数切片与结论

在整个整数范围使用 Paper 4 `sec:chowla` 开头的公因子矩。设 \(t=1/\log L\)、\(G=\exp(D_*(\log L)^2)\)，对充分大的 \(N\)，
\[
 \frac1N\sum_{n\bmod N}(n,N)^t
 =\prod_{p^\nu\parallel N}\left(1+(1-p^{-t})\sum_{j=1}^{\nu}p^{-(1-t)j}\right)\ll1.
\]
原文的证明仅用 CRT，且在 \(p\le L^2\) 时使用 \(p^t\le e^2\) 与 \(\sum_{p\le L^2}(\log p)/p\ll\log L\)，在更大素数用 \(\omega(N)\le L/\log2\)。因此 \((n,N)>G\) 的总数 \(\ll N L^{-D_*}\)，对本级数亦是可忽略的绝对误差。对保留切片写 \(g=(n,N)\)、\(Q=N/g\)、\(n=gU\)、\(N-n=gV\)。若 \(g\) 不是无平方的，原项为零。否则原积恰为
\[
 \mu(U)\mu(V)\mathbf1_{(UV,N)=1},\qquad U+V=Q.
\]
即使 \(g,Q\) 有公共素因子也成立。设 \(d=(g,r)\)。若 \(d\nmid a\) 切片为空。否则 \(gU\equiv a\pmod r\) 等价于
\[
 U\equiv (a/d)(g/d)^{-1}\pmod{r/d}.
\]
交换 \(U,V\) 时，剩余类变为 \(Q\) 减去原类，整数区间换成反射区间。两端是否典型在从 \(n,N-n\) 变到 \(U,V\) 后保持，因为活跃素数避开 \(N\)。应用恒等式 \(1=T(V)+E(V)T(U)+E(V)E(U)\)。最后一部分在原变量中一次付清双端异常质量。交换第二项后只需处理典型的 \(V\)，另一端的 \(E\) 掩码在 Type I 放进小因子，在 Type II 放进第二因子。第一因子 \(z\)-粗糙，所以没有新增命中。Type I 的 \((V,g)=1\) 用 \(\sum_{e\mid(V,g)}\mu(e)\) 展开。Type II 用标签外部系数中的同一单位掩码，活跃标签与 \(g\) 互素。\(U,V\ge Q/L^{D_*}\)、\(Q=N^{1-o(1)}\) 保证 §6.1 的盒条件。

取上一节的参数并令 \(\alpha_0=0\)。此时 \(2(\beta-\alpha)=1-5e_0/2\)，有严格余量 \(\epsilon-5e_0/2>0\)。双端异常质量因而为 \(O_{B,\epsilon}((H/r)L^{-1+\epsilon})\)。整个典型部分至多为
\[
 \ll_{B,S}\sum_{\substack{g\mid N\\g\le G}}(N/g)L^{-S}
 \ll_{B,S}NL^{-S}(1+\log G).
\]
取 \(S\ge B+6\) 即可吸收到 \(H/r\) 尺度。对任意复数点值权，在 \(I\) 的整数点按升序记 \(n_j\)，以 \(C_j\) 表示前缀和，则
\[
 \sum_j(C_j-C_{j-1})w(n_j)
 =C_m w(n_m)+\sum_{j<m}C_j\bigl(w(n_j)-w(n_{j+1})\bigr).
\]
右端由 \(\sup_j|C_j|\cdot\|w\|_{\mathrm{BV}(I)}\) 控制，开闭端点和跳点值均保留。该式亦用于上节的复权，以及与 \(1/\log n\) 相乘后的综合权。反射 Chowla 界得证。

## 7. 定理 5 的证明

写 \(a=A_1,b=A_2\)，\(x_1=mn,x_2=uv\)。直接方程 \(x_1+a q_0=x_2+b q_0=N\) 给出
\[
x_1-x_2=(b-a)q_0,\qquad bx_1-a x_2=N(b-a).
\tag{7.1}
\]
反过来，若 \((a,b)=1,\ a,b>0\)，则第二式等价于 \(b(N-x_1)=a(N-x_2)\)，故 \(a\mid N-x_1,\ b\mid N-x_2\)，商相等且唯一。若 \(x_1<N\) 则该商为正。共享标签素因子时直接从共同的 \(q_0\) 出发，反向等价需要上述互素假设。

由同窗 \(q_0|a-b|\le H\)，同标签支撑 \( |a-b|\le3Y\)，同余给 \(r_0\mid q_0(a-b)\)。写 \(g=(r_0,q_0)\)，两边除以 \(g\) 并消去互素的 \(q_0/g\)，得 \(r_0/g\mid a-b\)。因此任何异标签边都要求
\[
r_{\rm eff}\le3Y,\qquad \operatorname{lcm}(r_0,q_0)=q_0r_{\rm eff}\le H.
\tag{7.2}
\]
等号可由长度恰为相应间距的闭窗承载，统一陈述用严格不等式排除异标签。若同一余类写作 \(x_i\equiv c\bmod r_0\)，则 \(g\mid N-c\)，从而 \(r_0/(r_0,N-c)\mid r_{\rm eff}\)。这个只依赖余类的有效公差也可用于充分条件。若标签是 \(r_0\)-单位，\((r_0,N-c)=(r_0,q_0)\)，两种定义相同。侦察中移去整除公差的活跃素数后所用的公差正是最后这个有效公差。反射类为单位类时，有效公差就是原公差。

在裁剪特例中，设 \(N>1\)、\(L=\log N\)、\(Y>0\) 且 \(T\) 固定。若 \(N-x_i\ge N/L^T\)，\(q_0=(N-x_i)/A_i\ge N/(4YL^T)\)。于是 \(4HYL^T/N<1\) 推出 \(H<q_0\)。对固定 \(H=N^{\theta_0}\)，若 \(Y=N^{o(1)}\)，左边趋零。若只假定 \(N-x_i\ge c_0N\)，其中 \(c_0>0\) 固定，则可用 \(4HY/(c_0N)<1\)。这明确给出 \(q_0\asymp N/Y\) 中比较常数的作用。

原请求的两个数字条件单独使用时可同时失效。取 \(N=1024,\ H=32,\ Y=3,\ q_0=13,\ a=3,\ b=5\)，则 \(x_1=985=197\cdot5,\ x_2=959=137\cdot7\)。它们满足 (7.1)，落在 \([958,990]\)，都是 \(N\)-单位，且同余于 \(23\bmod26\)。虽然 \(HY/N=3/32<1\) 且原公差 \(26>3Y\)，标签差为 \(2\)。实际 \(r_{\rm eff}=2\)，而 \(H/q_0>2\)，符合 (7.2)。

为说明平方及历史路径的影响，固定窗口和余类，令 \(W_A(x)\) 为所有乘积等于 \(x\) 的盒权合并后乘以标签权，再令 \(S(q)=\sum_A W_A(N-Aq)\)。若每个允许的正商均满足对角化条件，展开 \(\sum_{q>0}|S(q)|^2\) 得
\[
\sum_{q>0}\sum_A |W_A(N-Aq)|^2.
\tag{7.3}
\]
同一乘积的不同因子分解留在 \(W_A(x)\) 内。对一条每边均取自该局部原始支撑并满足对角化条件的路径，若同一顶点在相邻两条边上共用同一个标签，则沿边应用 (7.1) 及对角化条件，所有标签恒定。结论适用于任意有限步数。Paper 4 在删去共享活跃素数的分支上只允许互素标签，大于 \(1\) 的相同标签在那一分支已被删除。所以直接局部化的原始异标签部分为空。Paper 4 的 \(K_{\rm min}=K_{\rm raw}-K_{\rm maj}\) 在原始等式外仍可有值，且实际历史算子允许中间点在局部窗外。上述代数结论适用于原始平方或逐边受限的历史构造。由此只能排除依赖该支撑的异标签抵消。∎

## 附录 A. Lean 4.36.0 形式化规范

接口针对仓库锁定的 Lean 4.36.0 与 Mathlib v4.36.0。按顺序拼接本附录的 Lean 代码块即可检查完整签名。已定义的有限和、尺度与解析谓词直接写作 Lean 定义。待证明的接口以 Prop 结构的字段给出，组装时可将这些字段的实例作为显式输入。未来实现代数、指数、有限和与组装定理时，逐项检查证明所依赖的公理。

```lean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import FareyGoldbach.Defs
import FareyGoldbach.RoughPrimeParity

open scoped BigOperators Classical Topology
open Filter MeasureTheory

set_option autoImplicit false

namespace FareyGoldbach.Paper5
noncomputable section
```

### A.1 `FareyGoldbach.Paper5.Exponents`

对实数使用 `Real.rpow` 所给的幂，`b`、`win` 应为全域定义。先证取小恒等式、三个闭段与严格余量，再用 `Real.rpow_add` 等证明尺度比较。

```lean
def b₀ (γ : ℝ) : ℝ := max (1 - γ) ((1 + γ) / 2)

def b (γ : ℝ) : ℝ := max ((1 + γ) / 2) (min (1 - γ) (3 / 4))

def win (γ : ℝ) : ℝ := 2 * b γ - 1

structure ExponentSignatures : Prop where
  b_is_min (γ : ℝ) :
      b γ = min (b₀ γ) (max ((1 + γ) / 2) (3 / 4))
  b_small {γ : ℝ} (h : γ ≤ 1 / 4) : b γ = 3 / 4
  b_middle {γ : ℝ} (h₁ : 1 / 4 ≤ γ) (h₂ : γ ≤ 1 / 3) :
      b γ = 1 - γ
  b_large {γ : ℝ} (h : 1 / 3 ≤ γ) : b γ = (1 + γ) / 2
  win_formula (γ : ℝ) :
      win γ = max γ (min (1 - 2 * γ) (1 / 2))
  win_at_third : win (1 / 3) = 1 / 3
  midscale_window_gap {γ η : ℝ} (hγ : γ ≤ 5 / 11) (hη : 0 < η) :
      η ≤ (1 / 2 + η) - win γ
  markov_exponent (γ l : ℝ) :
      1 + 2 * b γ + (l - win γ) / 4 - 2 * (1 - (l - win γ) / 8) =
        l - (l - win γ) / 2
  lower_exponent {γ δ : ℝ} (hγ : γ ≠ 1) :
      (((1 + γ) / 2) - δ - γ) / (1 - γ) = 1 / 2 - δ / (1 - γ)
  lower_exponent_gap {γ δ : ℝ} (hγ : γ < 1) (hδ : 0 < δ) :
      1 / 2 - δ / (1 - γ) < (1 / 2 : ℝ)
```

### A.2 `FareyGoldbach.Paper5.SharpBox`

方盒的两个端点集由实区间截取，保留开闭端点的约定。坏点计数中的范数常数 \(K\) 取自 \(G_1\) 在 \(d/8\) 处的平方范数界。卷积能量用对所有整数可和的平方质量表达。

```lean
noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

noncomputable def trigonometricPoly
    (S : Finset ℤ) (f : ℤ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ S, f n * e (α * (n : ℝ))

noncomputable def boxCoeff
    (U A : Finset ℕ) (c : ℕ → ℂ) (n : ℤ) : ℂ :=
  ∑ u ∈ U, ∑ a ∈ A, if (u : ℤ) * (a : ℤ) = n then c a else 0

noncomputable def addConvOn
    (S T : Finset ℤ) (f g : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ n ∈ S, if k - n ∈ T then f n * g (k - n) else 0

structure Paper5RealInterval where
  lo : ℝ
  hi : ℝ
  leftClosed : Bool
  rightClosed : Bool

def Paper5RealInterval.contains (I : Paper5RealInterval) (x : ℝ) : Prop :=
  (if I.leftClosed then I.lo ≤ x else I.lo < x) ∧
    (if I.rightClosed then x ≤ I.hi else x < I.hi)

noncomputable def Paper5RealInterval.naturals (I : Paper5RealInterval) : Finset ℕ :=
  (Finset.Icc ⌈I.lo⌉₊ ⌊I.hi⌋₊).filter fun n => I.contains (n : ℝ)

noncomputable def Paper5RealInterval.integers (I : Paper5RealInterval) : Finset ℤ :=
  (Finset.Icc ⌈I.lo⌉ ⌊I.hi⌋).filter fun n => I.contains (n : ℝ)

structure SharpBoxData (X : ℝ) where
  U : ℝ
  A : ℝ
  u_min : 1 ≤ U
  a_min : 1 ≤ A
  u_max : U ≤ X
  a_max : A ≤ X
  scale : U * A = X
  I_U : Paper5RealInterval
  I_A : Paper5RealInterval
  u_lo : U ≤ I_U.lo
  u_hi : I_U.hi ≤ 2 * U
  a_lo : A ≤ I_A.lo
  a_hi : I_A.hi ≤ 2 * A

noncomputable def sharpBoxSupport {X : ℝ} (B : SharpBoxData X) : Finset ℤ :=
  (B.I_U.naturals.product B.I_A.naturals).image fun ua => (ua.1 : ℤ) * (ua.2 : ℤ)

noncomputable def sharpBoxCoeff {X : ℝ} (B : SharpBoxData X) (n : ℤ) : ℂ :=
  boxCoeff B.I_U.naturals B.I_A.naturals
    (fun a => (ArithmeticFunction.moebius a : ℂ) * (Real.log (a : ℝ) : ℂ)) n

noncomputable def sharpBoxFourier {X : ℝ} (B : SharpBoxData X) (α : ℝ) : ℂ :=
  trigonometricPoly (sharpBoxSupport B) (sharpBoxCoeff B) α

noncomputable def sharpBoxConv {X : ℝ} (B : SharpBoxData X)
    (G₁ : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ n ∈ sharpBoxSupport B, sharpBoxCoeff B n * G₁ (k - n)

noncomputable def SquareMassBound (G₁ : ℤ → ℂ) (bound : ℝ) : Prop :=
  Summable (fun n : ℤ => ‖G₁ n‖ ^ (2 : ℕ)) ∧
    (∑' n : ℤ, ‖G₁ n‖ ^ (2 : ℕ)) ≤ bound

structure SharpBoxSignatures : Prop where
  sharp_box_fourier_two_bounds : DirichletGRH →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (X : ℝ) (B : SharpBoxData X) (α : ℝ), 3 ≤ X →
        ‖sharpBoxFourier B α‖ ≤ C * X ^ ε *
          min (B.A + B.U * Real.sqrt B.A) (B.U * Real.sqrt B.A + X ^ (3 / 4 : ℝ))
  sharp_box_fourier_exponent : DirichletGRH →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (X γ : ℝ) (B : SharpBoxData X) (α : ℝ), 3 ≤ X → B.U = X ^ γ →
        ‖sharpBoxFourier B α‖ ≤ C * X ^ (b γ + ε)
  sharp_box_convolution_energy : DirichletGRH →
    ∀ ε K : ℝ, 0 < ε → 0 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (X γ : ℝ) (B : SharpBoxData X) (G₁ : ℤ → ℂ),
        3 ≤ X → B.U = X ^ γ → SquareMassBound G₁ (K * X ^ (1 + ε / 2)) →
          SquareMassBound (sharpBoxConv B G₁) (C * X ^ (1 + 2 * b γ + ε))
  sharp_box_window_bad_count : DirichletGRH →
    ∀ d K : ℝ, 0 < d → 0 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (X γ lambdaWin : ℝ) (B : SharpBoxData X) (G₁ : ℤ → ℂ)
        (I : Paper5RealInterval),
        3 ≤ X → B.U = X ^ γ → d = lambdaWin - win γ → I.hi - I.lo = X ^ lambdaWin →
        SquareMassBound G₁ (K * X ^ (1 + d / 8)) →
          ((I.integers.filter fun N => X ^ (1 - d / 8) < ‖sharpBoxConv B G₁ N‖).card :
            ℝ) ≤ C * X ^ (lambdaWin - d / 2)
  box_fourier_factor
      (U A : Finset ℕ) (S : Finset ℤ) (c : ℕ → ℂ) (α : ℝ)
      (hs : ∀ u ∈ U, ∀ a ∈ A, (u : ℤ) * (a : ℤ) ∈ S) :
      trigonometricPoly S (boxCoeff U A c) α =
        ∑ a ∈ A, c a * (∑ u ∈ U, e (α * (u : ℝ) * (a : ℝ)))
  additive_fourier_factor
      (S T V : Finset ℤ) (f g : ℤ → ℂ) (α : ℝ)
      (hV : ∀ x ∈ S, ∀ y ∈ T, x + y ∈ V) :
      trigonometricPoly V (addConvOn S T f g) α =
        trigonometricPoly S f α * trigonometricPoly T g α
  finite_parseval (S : Finset ℤ) (f : ℤ → ℂ) :
      (∫ α in (0 : ℝ)..1, ‖trigonometricPoly S f α‖ ^ 2) =
        ∑ n ∈ S, ‖f n‖ ^ 2
  convolution_energy
      (S T V : Finset ℤ) (f g : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C)
      (hV : ∀ x ∈ S, ∀ y ∈ T, x + y ∈ V)
      (hF : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖trigonometricPoly S f α‖ ≤ C) :
      (∑ k ∈ V, ‖addConvOn S T f g k‖ ^ 2) ≤ C ^ 2 * (∑ k ∈ T, ‖g k‖ ^ 2)
  finite_bad_count
      (S : Finset ℤ) (f : ℤ → ℂ) {t : ℝ} (ht : 0 < t) :
      ((S.filter (fun k => t < ‖f k‖)).card : ℝ) * t ^ 2 ≤
        ∑ k ∈ S, ‖f k‖ ^ 2
```

最优性的复分析部分用以下三个命题明确连接，随后证明 `sharp_exponent_obstruction`。双变量方盒的 `α=0` 身份由 `box_fourier_factor` 专门化得到。

```lean
open ArithmeticFunction in
noncomputable def mertens (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (moebius n : ℂ)

def CriticalZetaZero : Prop :=
  ∃ ρ : ℂ, ρ.re = 1 / 2 ∧ riemannZeta ρ = 0

noncomputable def DyadicLogPower (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, 2 ≤ A →
    ‖∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊2 * A⌋₊,
      (ArithmeticFunction.moebius n : ℂ) * (Real.log (n : ℝ) : ℂ)‖ ≤ C * A ^ s

noncomputable def MertensPower (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ‖mertens x‖ ≤ C * x ^ s

noncomputable def FullZeroBoxPower (γ s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
    let U := X ^ γ
    let A := X ^ (1 - γ)
    ((Finset.Icc ⌈U⌉₊ ⌊2 * U⌋₊).card : ℝ) *
      ‖∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊2 * A⌋₊,
        (ArithmeticFunction.moebius n : ℂ) * (Real.log (n : ℝ) : ℂ)‖ ≤ C * X ^ s

structure SharpObstructionSignatures : Prop where
  dyadic_log_to_mertens {s : ℝ} (hs : 0 < s) :
      DyadicLogPower s → MertensPower s
  mertens_incompatible_with_zero {s : ℝ} (hs : s < 1 / 2)
      (hz : CriticalZetaZero) : ¬ MertensPower s
  sharp_exponent_obstruction {γ δ : ℝ} (hγ : γ < 1)
      (hδ : 0 < δ) (hs : 0 < 1 / 2 - δ / (1 - γ))
      (hz : CriticalZetaZero) : ¬ DyadicLogPower (1 / 2 - δ / (1 - γ))
  full_box_zero_exponent_obstruction {γ δ : ℝ}
      (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ : 0 < δ) (hz : CriticalZetaZero) :
      ¬ FullZeroBoxPower γ ((1 + γ) / 2 - δ)
```

`mertens_incompatible_with_zero` 的证明依赖 Mellin 积分全纯、`1/ζ` 的级数恒等式和复分析恒等定理。把临界零点存在性作为显式输入，避免把它隐含在指数算术或有限和模块。

### A.3 `FareyGoldbach.Paper5.ShortPrime`

在实现中 `Nat.Prime` 应用于两个实际素数变量。用 \(1\le a\) 保证反射差为正。有限三元和通过加法 Fourier 正交变成积分。下列指数参数独立于所选常数及实尺度的舍入。

```lean
noncomputable def shortPrimeTriple (P N : ℕ) (f : ℤ → ℂ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 P).filter Nat.Prime,
    ∑ q ∈ (Finset.Icc 1 N).filter Nat.Prime,
      if p + q < N then f ((N : ℤ) - p - q) else 0

noncomputable def shortPrimeQ12 (P : ℝ) : ℝ := P ^ (1 / 12 : ℝ)

structure ShortPrimeSignatures : Prop where
  major_budget {θ : ℝ} (hθ : 0 < θ) :
      0 < 9 * θ / 16 ∧
        (6 * (θ / 16) - (θ - θ / 16) + θ / 16) / 2 = -(θ / 4)
  minor_budget {θ : ℝ} (hθ : 0 < θ) :
      0 < θ / 32 ∧ θ / 32 ≤ θ / 10 ∧ θ / 32 ≤ (θ - θ / 16) / 2
  q12_scale_budget : ∀ P : ℝ, 0 < P →
      let Q₀ := shortPrimeQ12 P
      Q₀ ^ (6 : ℕ) / (P / (4 * Q₀)) = 4 * P ^ (-5 / 12 : ℝ) ∧
        Q₀ ^ (-1 / 2 : ℝ) = P ^ (-1 / 24 : ℝ)
  q12_major_budget :
      (6 * (1 / 12 : ℝ) - (1 - 1 / 12)) / 2 + 1 / 32 = -17 / 96
  q12_minor_budget :
      (1 / 12 : ℝ) / 2 = 1 / 24 ∧ (1 / 32 : ℝ) < 1 / 24 ∧ (1 / 24 : ℝ) < 1 / 10
  q12_absorb_logs : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ N : ℝ, 3 ≤ N → let P := N ^ θ
    P ^ (-17 / 96 : ℝ) * (Real.log N) ^ (1 / 2 : ℝ) +
      P ^ (-1 / 24 : ℝ) * (Real.log N) ^ (6 : ℕ) ≤ C * P ^ (-1 / 32 : ℝ)
  shortPrimeTriple_fourier (P N : ℕ) (f : ℤ → ℂ) :
      shortPrimeTriple P N f =
        ∫ α in (0 : ℝ)..1,
          trigonometricPoly ((Finset.Icc (1 : ℤ) P).filter
            (fun p => Nat.Prime p.toNat)) (fun _ => 1) α *
          trigonometricPoly ((Finset.Icc (1 : ℤ) N).filter
            (fun p => Nat.Prime p.toNat)) (fun _ => 1) α *
          trigonometricPoly (Finset.Icc (1 : ℤ) N) f α *
          e (-(N : ℝ) * α)
```

主弧引理的输出形状如下。对 `f` 需先导出有理扭曲级数的 (3.2) 的增长界，其输入是逆 \(L\) 界和 Euler 恒等式。后续采用 `MeasureTheory.Lp` 上的对数变量 Plancherel 与加法 Plancherel。局部均方常数必须同时对 \(h,q,N,H\) 一致。

```lean
def IsParitySign (f : ArithmeticFunction ℤ) : Prop :=
  f = ArithmeticFunction.moebius ∨ f = ArithmeticFunction.liouville

noncomputable def parityOnInt (f : ArithmeticFunction ℤ) (n : ℤ) : ℂ :=
  if 0 < n then (f n.toNat : ℂ) else 0

noncomputable def LocalArcInput (f : ℤ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (N q : ℕ) (h : ℤ) (H : ℝ), 3 ≤ N → 0 < q → 1 ≤ H →
      (∫ β in (-1 / (2 * H))..(1 / (2 * H)),
        ‖trigonometricPoly (Finset.Icc (1 : ℤ) N) f
          ((h : ℝ) / (q : ℝ) + β)‖ ^ 2) ≤
        C * (q : ℝ) ^ (4 : ℕ) * (N : ℝ) ^ (1 + ε) / H

structure LocalArcSignatures : Prop where
  parity_local_energy : DirichletGRH →
    ∀ f : ArithmeticFunction ℤ, IsParitySign f → LocalArcInput (parityOnInt f)
```

#### 定理 2 的粗糙截断与主项

`RoughPrimeParity.IsRough` 使用严格下界 \(P^-(n)>y\)，且包括 \(n=1\)。`shortPrimeTriple` 沿用两个素数均无权的归一化。\(P\) 的实截断通过向下取整表示。`DickmanData` 记录 Dickman 函数的规范化，级数使用仓库的 Ramanujan 和。

```lean
noncomputable def roughCoeff (f : ArithmeticFunction ℤ) (y : ℝ) (n : ℕ) : ℂ :=
  if RoughPrimeParity.IsRough y n then (f n : ℂ) else 0

noncomputable def roughTriple (P N : ℕ) (f : ArithmeticFunction ℤ) (y : ℝ) : ℂ :=
  shortPrimeTriple P N (fun n => roughCoeff f y n.toNat)

noncomputable def primeCountReal (N : ℕ) : ℝ := Nat.primeCounting N

noncomputable def logScale (N : ℕ) : ℝ := Real.log (N : ℝ)

noncomputable def tripleScale (P N : ℕ) : ℝ :=
  primeCountReal P * (N : ℝ) / logScale N ^ (2 : ℕ)

noncomputable def tripleArchimedean (P N : ℕ) : ℝ :=
  (∑ p ∈ (Finset.Icc 2 P).filter Nat.Prime, ((N : ℝ) - (p : ℝ))) /
    logScale N ^ (2 : ℕ)

noncomputable def primePoly (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, e ((p : ℝ) * α)

noncomputable def longPrimeKernel (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 N, e ((n : ℝ) * β) / (Real.log (n : ℝ) : ℂ)

noncomputable def SharpPrimeLocalEnergy : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ (N q : ℕ) (a : ℤ) (ξ : ℝ), 3 ≤ N → 1 ≤ q →
      (q : ℝ) ≤ logScale N ^ B → Nat.Coprime a.natAbs q →
      (N : ℝ)⁻¹ ≤ ξ → ξ ≤ 1 / (8 * (q : ℝ) ^ 2) →
      (∫ β in (-ξ)..ξ,
        ‖primePoly N ((a : ℝ) / (q : ℝ) + β) -
          ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
            longPrimeKernel N β‖ ^ 2) ≤ C * (N : ℝ) * ξ * (q : ℝ) ^ 6 *
              logScale N ^ (6 : ℕ)

noncomputable def singularSeries (arity N : ℕ) : ℂ :=
  ∑' q : ℕ, (ArithmeticFunction.moebius (q + 1) : ℂ) ^ arity *
    FareyGoldbach.ramanujanSum (q + 1) N / ((q + 1).totient : ℂ) ^ arity

structure DickmanData where
  rho : ℝ → ℝ
  rho_zero : ∀ u < 0, rho u = 0
  rho_one : ∀ u ∈ Set.Icc (0 : ℝ) 1, rho u = 1
  rho_continuous : ContinuousOn rho (Set.Ici 0)
  rho_delay : ∀ u > 1, HasDerivAt rho (-rho (u - 1) / u) u
  rho_pos : ∀ u ≥ 0, 0 < rho u

noncomputable def roughnessU (N : ℕ) (y : ℝ) : ℝ :=
  logScale N / Real.log y

noncomputable def dickmanThreshold (N : ℕ) (y : ℝ) : ℝ :=
  let u := roughnessU N y
  u * Real.log u / Real.log (logScale N)

noncomputable def cutoffBudget (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)

noncomputable def sieveRatio (N : ℕ) (y : ℝ) : ℝ :=
  Real.log (cutoffBudget N) / Real.log y

noncomputable def blockCeiling (y : ℝ) (j : ℕ) : ℝ :=
  y ^ ((1 / 2 : ℝ) ^ j)

noncomputable def blockOrder (s : ℝ) : ℕ := 2 * ⌊s / 8⌋₊

noncomputable def twoPrimeCount (P N : ℕ) : ℕ :=
  ((Finset.Icc 2 P).filter fun p => p.Prime ∧ p < N ∧ (N - p).Prime).card

noncomputable def thirdPrimeCount (P N : ℕ) (y : ℝ) : ℕ :=
  (((Finset.Icc 2 P).filter Nat.Prime).product
    ((Finset.Icc 2 N).filter Nat.Prime) |>.filter fun pq =>
      pq.1 + pq.2 < N ∧ (N - (pq.1 + pq.2)).Prime ∧
        y < (↑(N - (pq.1 + pq.2)) : ℝ)).card

noncomputable def SharpRoughPoly (N : ℕ) (f : ArithmeticFunction ℤ)
    (y β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, roughCoeff f y n * e ((n : ℝ) * β)

noncomputable def NarrowArcParityClaim : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (N q : ℕ) (h : ℤ) (f : ArithmeticFunction ℤ) (y W β : ℝ),
      3 ≤ N → 1 ≤ q → (q : ℝ) < y → Nat.Coprime h.natAbs q →
      2 ≤ y → y ≤ (N : ℝ) → 0 ≤ W → |β| ≤ W / (N : ℝ) → IsParitySign f →
      ‖SharpRoughPoly N f y ((h : ℝ) / (q : ℝ) + β) -
          ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
            SharpRoughPoly N f y β‖ ≤
        K * (q : ℝ) * (1 + W) * (1 + (N : ℝ) / Real.sqrt y) * logScale N ^ (2 : ℕ)

noncomputable def TripleSavingAt (A C K : ℝ) (N : ℕ) (y : ℝ) : Prop :=
  ∀ (P : ℕ) (f : ArithmeticFunction ℤ),
    2 ≤ P → logScale N ^ C ≤ (P : ℝ) → P ≤ N → IsParitySign f →
    ‖roughTriple P N f y‖ ≤ K * primeCountReal P * primeCountReal N * logScale N ^ (-A)

noncomputable def StretchRoughUpper (α : ℝ) (N : ℕ) : ℝ :=
  Real.exp (logScale N ^ α)

noncomputable def NearPowerRoughUpper (c : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ (c / Real.log (logScale N))

noncomputable def TripleSmallRoughClaim : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    (∀ α : ℝ, 0 < α → α < 1 → ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (N : ℕ) (y : ℝ), N₀ ≤ N → 1 ≤ y → y ≤ StretchRoughUpper α N →
        TripleSavingAt A C K N y) ∧
    (∀ c : ℝ, 0 < c → ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (N : ℕ) (y : ℝ), N₀ ≤ N → 1 ≤ y → y ≤ NearPowerRoughUpper c N →
        TripleSavingAt A C K N y) ∧
    (∀ y : ℕ → ℝ, (∀ᶠ N : ℕ in atTop, 1 < y N ∧ y N ≤ (N : ℝ)) →
      Tendsto (fun N => dickmanThreshold N (y N)) atTop atTop →
      ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N → TripleSavingAt A C K N (y N))

noncomputable def TripleRelativeClaim : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ y : ℕ → ℝ,
    (∀ᶠ N : ℕ in atTop, 1 < y N ∧ y N ≤ (N : ℝ)) →
    Tendsto (fun N => Real.log (y N) / logScale N) atTop (𝓝 0) →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (N P : ℕ) (f : ArithmeticFunction ℤ), N₀ ≤ N →
        2 ≤ P → logScale N ^ C₁ ≤ (P : ℝ) → P ≤ N → IsParitySign f →
        ‖roughTriple P N f (y N)‖ ≤
          ε * primeCountReal P * primeCountReal N / Real.log (y N)

noncomputable def TripleFixedPowerClaim (D : DickmanData) : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (N P : ℕ) (f : ArithmeticFunction ℤ), N₀ ≤ N →
        2 ≤ P → logScale N ^ C₀ ≤ (P : ℝ) → P ≤ N → IsParitySign f →
        ‖roughTriple P N f ((N : ℝ) ^ δ) +
          (D.rho (1 / δ - 1) : ℂ) * singularSeries 3 N * (tripleArchimedean P N : ℂ)‖ ≤
            ε * tripleScale P N

noncomputable def TripleTransitionClaim (D : DickmanData) : Prop :=
  ∀ M₀ : ℝ, 0 < M₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ → ℕ) (y : ℕ → ℝ) (P : ℕ → ℕ) (f : ArithmeticFunction ℤ),
      IsParitySign f →
      Tendsto N atTop atTop →
      (∀ k : ℕ, 3 ≤ N k ∧ Odd (N k) ∧ 1 < y k ∧ y k ≤ (N k : ℝ)) →
      Tendsto (fun k => roughnessU (N k) (y k)) atTop atTop →
      (∀ᶠ k : ℕ in atTop, dickmanThreshold (N k) (y k) ≤ M₀) →
      (∀ᶠ k : ℕ in atTop,
        2 ≤ P k ∧ logScale (N k) ^ C ≤ (P k : ℝ) ∧ P k ≤ N k) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
        let d := D.rho (roughnessU (N k) (y k) - 1)
        ‖roughTriple (P k) (N k) f (y k) +
          (d : ℂ) * singularSeries 3 (N k) * (tripleArchimedean (P k) (N k) : ℂ)‖ ≤
          ε * d * tripleScale (P k) (N k)

noncomputable def tripleKernel (P N : ℕ) (f : ArithmeticFunction ℤ) (y : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 2 P, ∑ n ∈ Finset.Ico 2 (N - m),
    roughCoeff f y (N - m - n) /
      ((Real.log (m : ℝ) : ℂ) * (Real.log (n : ℝ) : ℂ))

noncomputable def TriplePrincipalReduction : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
    ∀ (N P : ℕ) (f : ArithmeticFunction ℤ) (y : ℝ), N₀ ≤ N →
      2 ≤ P → logScale N ^ C ≤ (P : ℝ) → P ≤ N → IsParitySign f →
      Real.exp (logScale N ^ (3 / 5 : ℝ)) ≤ y → y ≤ (N : ℝ) →
      ‖roughTriple P N f y - singularSeries 3 N * tripleKernel P N f y‖ ≤
        K * primeCountReal P * (N : ℝ) * logScale N ^ (-M)

noncomputable def bonferroniBlockFactors (y : ℝ) (d j : ℕ) : Finset ℕ :=
  d.primeFactors.filter fun p => blockCeiling y (j + 1) < (p : ℝ) ∧
    (p : ℝ) ≤ blockCeiling y j

noncomputable def blockBonferroniWeight (N : ℕ) (y : ℝ) (J d : ℕ) : ℝ :=
  if Squarefree d ∧ (∀ p ∈ d.primeFactors, (p : ℝ) ≤ y) ∧
      (∀ j < J, (bonferroniBlockFactors y d j).card ≤ blockOrder (sieveRatio N y))
    then (ArithmeticFunction.moebius d : ℝ) else 0

structure BlockBonferroniData (N : ℕ) (y : ℝ) where
  J : ℕ
  last_block : blockCeiling y J < 2
  last_block_min : ∀ j < J, 2 ≤ blockCeiling y j
  weights : ℕ → ℝ
  weights_eq : ∀ d : ℕ, weights d = blockBonferroniWeight N y J d
  support_budget :
    (∑ j ∈ Finset.range J, (blockOrder (sieveRatio N y) + 1 : ℕ) *
        Real.log (blockCeiling y j)) ≤ Real.log (cutoffBudget N)
  coeff_support : ∀ d : ℕ, weights d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ cutoffBudget N

noncomputable def StrongBlockBonferroni : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ M : ℝ, 0 < M →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ (N : ℕ) (y : ℝ), N₀ ≤ N → 2 ≤ y → 8 ≤ sieveRatio N y →
        Real.log (logScale N) ≤ M * sieveRatio N y →
        ∃ B : BlockBonferroniData N y,
          (∑ n ∈ Finset.Icc 1 N,
            |(if RoughPrimeParity.IsRough y n then (1 : ℝ) else 0) -
              ∑ d ∈ n.divisors, B.weights d|) ≤
            C * ((N : ℝ) * Real.exp (-c₀ * sieveRatio N y *
               Real.log (sieveRatio N y)) + (B.J : ℝ) * cutoffBudget N)

structure RoughTripleSignatures (D : DickmanData) : Prop where
  sharp_prime_local_energy : DirichletGRH → SharpPrimeLocalEnergy
  block_order : ∀ s : ℝ, 8 ≤ s →
    Even (blockOrder s) ∧ (blockOrder s : ℝ) ≤ s / 4 ∧
      s / 4 - 2 < (blockOrder s : ℝ)
  strong_block_bonferroni : StrongBlockBonferroni
  dickman_boundary : ∀ y : ℕ → ℝ,
    (∀ᶠ N : ℕ in atTop, 1 < y N ∧ y N ≤ (N : ℝ)) →
    (Tendsto (fun N => dickmanThreshold N (y N)) atTop atTop ↔
      ∀ A : ℝ, 0 < A →
        Tendsto (fun N => logScale N ^ A * D.rho (roughnessU N (y N) - 1))
          atTop (𝓝 0))
  narrow_arc_parity : DirichletGRH → NarrowArcParityClaim
  principal_reduction : DirichletGRH → TriplePrincipalReduction
  small_rough : DirichletGRH → TripleSmallRoughClaim
  subpower_relative : DirichletGRH → TripleRelativeClaim
  transition_asymptotic : DirichletGRH → TripleTransitionClaim D
  fixed_power : DirichletGRH → TripleFixedPowerClaim D
  half_power_exact : ∀ (P N : ℕ) (δ : ℝ) (f : ArithmeticFunction ℤ),
    3 ≤ N → 1 / 2 ≤ δ → IsParitySign f →
    roughTriple P N f ((N : ℝ) ^ δ) =
      (twoPrimeCount P (N - 1) : ℂ) - (thirdPrimeCount P N ((N : ℝ) ^ δ) : ℂ)
  unsifted_power_saving : DirichletGRH → ∀ θ : ℝ, 0 < θ → θ < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (f : ArithmeticFunction ℤ), 3 ≤ N →
      IsParitySign f → let P := ⌊(N : ℝ) ^ θ⌋₊
      ‖roughTriple P N f 1‖ ≤ C * primeCountReal P * primeCountReal N *
        (N : ℝ) ^ (-(θ / 32))
```

`blockOrder` 是不超过 \(s/4\) 的最大偶数，余项所用的阶数为 \(k+1\)。`dickman_boundary` 刻画 Dickman 系数比任意对数幂消失更快的条件。在 \(P=o(N)\) 时，`tripleArchimedean` 与 `tripleScale` 渐近相等。`half_power_exact` 保留第三变量 \(a=1\)，该项由 \(N-1\) 的无权二素数计数表达。

### A.4 定理 3 的接口

对每个缩减分数 \(a/q\)，相邻 Farey 分母用左右行列式为一的同余式表示。单元端点在相邻分数的中介分数处。均方的系数采用指数平滑，`signed = false` 对应移除对数权时所用的无符号粗糙系数。

```lean
noncomputable def pairScale (X : ℕ) : ℝ := (X : ℝ) / logScale X ^ (2 : ℕ)

noncomputable def primePairParity (N : ℕ) (f : ArithmeticFunction ℤ) (y : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Ico 2 N).filter Nat.Prime, roughCoeff f y (N - p)

def window (X H : ℕ) : Finset ℕ := Finset.Icc X (X + H)

noncomputable def realClosedWindow (X H : ℝ) : Finset ℕ :=
  Finset.Icc ⌈X⌉₊ ⌊X + H⌋₊

noncomputable def realWindowRoundedLength (X H : ℝ) : ℕ :=
  ⌊X + H⌋₊ - ⌈X⌉₊

noncomputable def realPairScale (X : ℝ) : ℝ := X / Real.log X ^ (2 : ℕ)

def fareyOrder (H : ℕ) : ℕ := max 4 (Nat.sqrt H)

def fareyNeighbor (Q a q : ℕ) (right : Bool) : ℕ :=
  ((Finset.Icc 1 Q).filter fun s =>
    Nat.ModEq q (a * s) (if right then q - 1 else 1)).sup id

noncomputable def fareyHalfWidth (Q a q : ℕ) (right : Bool) : ℝ :=
  1 / ((q : ℝ) * ((q : ℝ) + fareyNeighbor Q a q right))

noncomputable def smoothedPoly (X : ℕ) (g : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑' n : ℕ, g (n + 1) * (Real.exp (-(↑(n + 1) : ℝ) / (X : ℝ)) : ℂ) *
    e (α * (↑(n + 1) : ℝ))

noncomputable def siftedCoeff (f : ArithmeticFunction ℤ) (signed : Bool)
    (y : ℝ) (n : ℕ) : ℂ :=
  if RoughPrimeParity.IsRough y n then (if signed then (f n : ℂ) else 1) else 0

noncomputable def fareyProjectionError (X H : ℕ) (f : ArithmeticFunction ℤ)
    (signed : Bool) (y : ℝ) (N : ℕ) : ℂ :=
  let Q := fareyOrder H
  (Real.exp ((N : ℝ) / (X : ℝ)) : ℂ) *
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    ∫ β in (-fareyHalfWidth Q a q false)..(fareyHalfWidth Q a q true),
      let α := (a : ℝ) / (q : ℝ) + β
      (smoothedPoly X (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) α -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
          smoothedPoly X (fun _ => 1) β) *
        smoothedPoly X (siftedCoeff f signed y) α * e (-(N : ℝ) * α))

noncomputable def p2Bad (D : DickmanData) (X H : ℕ) (δ ε : ℝ)
    (f : ArithmeticFunction ℤ) : Finset ℕ :=
  (window X H).filter fun N => Even N ∧
    ε * pairScale X <
      ‖primePairParity N f ((N : ℝ) ^ δ) +
        (D.rho (1 / δ - 1) : ℂ) * singularSeries 2 N * (pairScale N : ℂ)‖

noncomputable def p2RealBad (D : DickmanData) (X H δ ε : ℝ)
    (f : ArithmeticFunction ℤ) : Finset ℕ :=
  (realClosedWindow X H).filter fun N => Even N ∧
    ε * realPairScale X <
      ‖primePairParity N f ((N : ℝ) ^ δ) +
        (D.rho (1 / δ - 1) : ℂ) * singularSeries 2 N * (pairScale N : ℂ)‖

def P2ShortParameters (X H : ℕ) : Prop :=
  3 ≤ X ∧ 1 ≤ H ∧ H ≤ X ∧ (H : ℝ) ≤ 2 * logScale X ^ (7 : ℕ)

noncomputable def weightedPairParity (N : ℕ) (f : ArithmeticFunction ℤ)
    (signed : Bool) (y : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
    siftedCoeff f signed y (N - n)

noncomputable def roughPrefix (f : ArithmeticFunction ℤ) (signed : Bool)
    (y : ℝ) (t : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 t, siftedCoeff f signed y n

noncomputable def P2LocalEnergyInput (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X H : ℕ) (f : ArithmeticFunction ℤ) (signed : Bool),
      P2ShortParameters X H → IsParitySign f →
      (∑ N ∈ window X H,
        ‖fareyProjectionError X H f signed ((X : ℝ) ^ δ) N‖ ^ 2) ≤
          C * (X : ℝ) ^ 2 * Real.sqrt (H : ℝ) * logScale X

noncomputable def P2SingularTailInput : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X H Q : ℕ, 3 ≤ X → 1 ≤ H → H ≤ X → 2 ≤ Q → Q ≤ X →
    (∑ N ∈ window X H, ‖singularSeries 2 N - FareyGoldbach.singularTrunc 1 N Q‖) /
      (H : ℝ) ≤ C * (Real.log (2 * (Q : ℝ)) / (Q : ℝ) + logScale X / (H : ℝ))

structure P2AssemblyInputs (D : DickmanData) (δ : ℝ) : Prop where
  energy : P2LocalEnergyInput δ
  tail_average : P2SingularTailInput
  projection : ∃ C : ℝ, 0 < C ∧
    ∀ (X H N : ℕ) (f : ArithmeticFunction ℤ) (signed : Bool),
      P2ShortParameters X H → N ∈ window X H → IsParitySign f →
      let y := (X : ℝ) ^ δ
      ‖weightedPairParity N f signed y -
          FareyGoldbach.singularTrunc 1 N (fareyOrder H) * roughPrefix f signed y (N - 1) -
          fareyProjectionError X H f signed y N‖ ≤ C * (X : ℝ) / logScale X ^ (3 : ℕ)
  prefix_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (X H N : ℕ) (f : ArithmeticFunction ℤ) (signed : Bool),
      P2ShortParameters X H → N ∈ window X H → IsParitySign f →
      ‖roughPrefix f signed ((X : ℝ) ^ δ) (N - 1)‖ ≤ C * (X : ℝ) / logScale X
  signed_prefix_main : ∃ C : ℝ, 0 < C ∧
    ∀ (X H N : ℕ) (f : ArithmeticFunction ℤ),
      P2ShortParameters X H → N ∈ window X H → IsParitySign f →
      ‖roughPrefix f true ((X : ℝ) ^ δ) (N - 1) +
          (D.rho (1 / δ - 1) * (N : ℝ) / logScale N : ℝ)‖ ≤ C * pairScale X
  singular_series_growth : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
    ‖singularSeries 2 N‖ ≤ C * Real.log (Real.log (3 * (N : ℝ)))
  remove_log_weight : ∃ C : ℝ, 0 < C ∧
    ∀ (X H N : ℕ) (f : ArithmeticFunction ℤ),
      P2ShortParameters X H → N ∈ window X H → IsParitySign f →
      let y := (X : ℝ) ^ δ
      ‖primePairParity N f y - weightedPairParity N f true y / (logScale N : ℂ)‖ ≤
        C * ((X : ℝ) / logScale X ^ (4 : ℕ) + Real.sqrt (X : ℝ) * logScale X +
          (Real.log (logScale X) / logScale X ^ (2 : ℕ)) *
            ‖weightedPairParity N f false y‖)
  unfreeze_cutoff : ∃ C : ℝ, 0 < C ∧
    ∀ (X H N : ℕ) (f : ArithmeticFunction ℤ),
      P2ShortParameters X H → N ∈ window X H → IsParitySign f →
      ‖primePairParity N f ((N : ℝ) ^ δ) - primePairParity N f ((X : ℝ) ^ δ)‖ ≤
        C * (X : ℝ) ^ (1 - δ)

noncomputable def P2IntegerWindowConclusion (D : DickmanData) (δ : ℝ)
    (f : ArithmeticFunction ℤ) : Prop :=
  ∀ X H : ℕ → ℕ, Tendsto X atTop atTop →
    (∀ᶠ j in atTop, 1 ≤ H j ∧ H j ≤ X j) →
    Tendsto (fun j => (H j : ℝ) / logScale (X j) ^ (6 : ℕ)) atTop atTop →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => ((p2Bad D (X j) (H j) δ ε f).card : ℝ) / (H j : ℝ))
        atTop (𝓝 0)

noncomputable def P2RealWindowConclusion (D : DickmanData) (δ : ℝ)
    (f : ArithmeticFunction ℤ) : Prop :=
  ∀ X H : ℕ → ℝ, Tendsto X atTop atTop →
    (∀ᶠ j in atTop, 1 ≤ H j ∧ H j ≤ X j) →
    Tendsto (fun j => H j / Real.log (X j) ^ (6 : ℕ)) atTop atTop →
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => ((p2RealBad D (X j) (H j) δ ε f).card : ℝ) / H j)
        atTop (𝓝 0)

structure RoughWindowSignatures (D : DickmanData) : Prop where
  real_window_rounding : ∀ X H : ℝ, 3 ≤ X → 1 ≤ H →
    realClosedWindow X H = window ⌈X⌉₊ (realWindowRoundedLength X H) ∧
      (∀ n : ℕ, n ∈ realClosedWindow X H ↔ X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H) ∧
      X ≤ (⌈X⌉₊ : ℝ) ∧ (⌈X⌉₊ : ℝ) < X + 1 ∧
      H - 2 < (realWindowRoundedLength X H : ℝ) ∧
      (realWindowRoundedLength X H : ℝ) ≤ H
  assemble_integer_short_window :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → P2AssemblyInputs D δ →
      ∀ f : ArithmeticFunction ℤ, IsParitySign f → P2IntegerWindowConclusion D δ f
  integer_to_real_short_window :
    ∀ (δ : ℝ) (f : ArithmeticFunction ℤ),
      P2IntegerWindowConclusion D δ f → P2RealWindowConclusion D δ f
  analytic_assembly_inputs : DirichletGRH →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → P2AssemblyInputs D δ
  farey_order_scale : ∀ H : ℕ, 16 ≤ H →
    Real.sqrt (H : ℝ) / 2 ≤ (fareyOrder H : ℝ) ∧
      (fareyOrder H : ℝ) ≤ Real.sqrt (H : ℝ)
  local_energy : DirichletGRH →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → P2LocalEnergyInput δ
  exception_count : ∀ (X H : ℕ) (E : ℕ → ℂ) {C ε : ℝ},
    3 ≤ X → 0 < ε →
    (∑ N ∈ window X H, ‖E N‖ ^ 2) ≤
      C * (X : ℝ) ^ 2 * Real.sqrt (H : ℝ) * logScale X →
    (((window X H).filter fun N => ε * (X : ℝ) / logScale X < ‖E N‖).card : ℝ) ≤
      C * (ε ^ (2 : ℕ))⁻¹ * Real.sqrt (H : ℝ) * logScale X ^ (3 : ℕ)
  window_rate : ∀ X H : ℕ → ℕ,
    Tendsto X atTop atTop →
    Tendsto (fun j => (H j : ℝ) / logScale (X j) ^ (6 : ℕ)) atTop atTop →
    Tendsto (fun j => logScale (X j) ^ (3 : ℕ) / Real.sqrt (H j : ℝ)) atTop (𝓝 0)
  singular_tail_average : P2SingularTailInput
  fixed_power_short_window : DirichletGRH →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∀ f : ArithmeticFunction ℤ, IsParitySign f → P2IntegerWindowConclusion D δ f
  fixed_power_real_short_window : DirichletGRH →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∀ f : ArithmeticFunction ℤ, IsParitySign f → P2RealWindowConclusion D δ f
```

`exception_count` 给出加权容差 \(\varepsilon X/L\) 下的 \(O(\varepsilon^{-2}\sqrt H L^3)\) 例外集；`window_rate` 把该数量级转化为 \(H/L^6\to\infty\) 时的密度结论。`fixed_power_short_window` 直接量化任意一列短窗；对每个固定正容差的例外密度趋零与文中的一致小 \(o\) 表述等价。

实际实窗先用左端上取整和右端下取整转成整数窗，窗长差小于二且左端差小于一。均方、中心投影、奇异级数尾、粗糙前缀、借助无符号加权和去权以及恢复移动筛界均以独立接口进入组装。整数窗组装对长窗作分块，再由取整传递到实窗。尾界按正文 (5.4) 采用对数除以分母的形式。

### A.5 `FareyGoldbach.Paper5.SharedCofactor`

复用 `QuantitativeTarget3A.determinant_of_direct` 与
`QuantitativeTarget3A.direct_positive_cofactor_iff`。该模块补齐带正商、公差及整数标签的接口。路径用一个全局顶点标签函数绑定各边端点，使相邻边在共享顶点上的标签一致。除法中的 \(r,q\) 为自然数，其余带符号差在 \(\mathbb Z\) 或 \(\mathbb R\) 中算。

```lean
def effStep (r q : ℕ) : ℕ := r / r.gcd q

structure SharedCofactorSignatures : Prop where
  cofactor_difference
      {N x₁ x₂ A₁ A₂ : ℤ} {q : ℕ}
      (h₁ : x₁ + A₁ * q = N) (h₂ : x₂ + A₂ * q = N) :
      x₁ - x₂ = (A₂ - A₁) * q
  effective_step_dvd {r q : ℕ} {z : ℤ} (hr : 0 < r)
      (h : (r : ℤ) ∣ (q : ℤ) * z) : (effStep r q : ℤ) ∣ z
  effective_step_lcm {r q : ℕ} (hq : 0 < q) :
      q * effStep r q = Nat.lcm r q
  divisor_gap {d : ℕ} {z : ℤ} (hd : 0 < d)
      (hdiv : (d : ℤ) ∣ z) (hgap : |(z : ℝ)| < (d : ℝ)) : z = 0
  localized_shared_cofactor
      {N x₁ x₂ A₁ A₂ : ℤ} {q r : ℕ} {Y H : ℝ}
      (hq : 0 < q) (hr : 0 < r)
      (h₁ : x₁ + A₁ * q = N) (h₂ : x₂ + A₂ * q = N)
      (hA₁ : (A₁ : ℝ) ∈ Set.Icc Y (4 * Y))
      (hA₂ : (A₂ : ℝ) ∈ Set.Icc Y (4 * Y))
      (hwin : |((x₁ - x₂ : ℤ) : ℝ)| ≤ H)
      (hclass : (r : ℤ) ∣ x₁ - x₂) :
      ((effStep r q : ℤ) ∣ A₁ - A₂) ∧
        |((A₁ - A₂ : ℤ) : ℝ)| ≤ min (3 * Y) (H / (q : ℝ)) ∧
        (min (3 * Y) (H / (q : ℝ)) < (effStep r q : ℝ) → A₁ = A₂ ∧ x₁ = x₂)
  short_window_from_trim {N H Y T q : ℝ}
      (hN : 1 < N) (hY : 0 < Y)
      (hq : N / (4 * Y * (Real.log N) ^ T) ≤ q)
      (hwin : 4 * H * Y * (Real.log N) ^ T / N < 1) : H < q
  label_constant_on_path (vertexLabel edgeLeftLabel edgeRightLabel : ℕ → ℤ) (k : ℕ)
      (hvertex : ∀ i < k,
        edgeLeftLabel i = vertexLabel i ∧ edgeRightLabel i = vertexLabel (i + 1))
      (hdiagonal : ∀ i < k, edgeLeftLabel i = edgeRightLabel i) :
      ∀ i ≤ k, vertexLabel i = vertexLabel 0
  diagonal_square {ι : Type*} [DecidableEq ι]
      (S : Finset ι) (w : ι → ℂ)
      (h : ∀ i ∈ S, ∀ j ∈ S, w i ≠ 0 → w j ≠ 0 → i = j) :
      ‖∑ i ∈ S, w i‖ ^ 2 = ∑ i ∈ S, ‖w i‖ ^ 2
```

### A.6 `FareyGoldbach.Paper5.Localization` 与 `AnalyticInputs`

对约化公差用自然数 `Nat.ModEq`。CRT、Bonferroni 与反射交换可独立于 GRH 验证。剥离强制除数后的 `d` 可整除 \(r\) 但可与 \(r/d\) 有公共素因子，特征展开以实际约化单位群为准。

```lean
structure LocalizationSignatures : Prop where
  local_modulus_budget {N H L B : ℝ} {r : ℕ}
      (hN : 0 < N) (hH : 0 < H) (hHN : H ≤ N)
      (h : N * (r : ℝ) / H ≤ L ^ B) :
      (r : ℝ) ≤ L ^ B ∧ N * (r : ℝ) / L ^ B ≤ H
  mul_residue_reduce {m n a r : ℕ} (hr : 0 < r)
      (hm : Nat.Coprime m r) :
      Nat.ModEq r (m * n) a ↔
        (r.gcd a ∣ n) ∧
        Nat.ModEq (r / r.gcd a) (m * (n / r.gcd a)) (a / r.gcd a)
  reflected_residue {N u r a : ℕ} (hu : u ≤ N) :
      Nat.ModEq r u a → Int.ModEq (r : ℤ)
        ((N - u : ℕ) : ℤ) ((N : ℤ) - a)
  exchange_mask (TU TV : ℂ) :
      TV + (1 - TV) * TU + (1 - TV) * (1 - TU) = 1
  alternating_binomial {h : ℕ} (hh : 0 < h) (s : ℕ) :
      (∑ j ∈ Finset.range (s + 1), (-1 : ℤ) ^ j * (h.choose j : ℤ)) =
        (-1 : ℤ) ^ s * ((h - 1).choose s : ℤ)

structure LocalRealInterval where
  lower : ℝ
  upper : ℝ
  leftClosed : Bool
  rightClosed : Bool

def LocalRealInterval.length (I : LocalRealInterval) : ℝ := I.upper - I.lower

def LocalRealInterval.Contains (I : LocalRealInterval) (x : ℝ) : Prop :=
  (I.lower < x ∨ I.leftClosed = true ∧ I.lower = x) ∧
    (x < I.upper ∨ I.rightClosed = true ∧ x = I.upper)

def localIntegerPoints (I : LocalRealInterval) (lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc lo hi).filter fun n => I.Contains (n : ℝ)

def localJ (N : ℕ) (I : LocalRealInterval) : Finset ℕ :=
  localIntegerPoints I 1 (N - 1)

def localAP (N r : ℕ) (a : ℤ) (I : LocalRealInterval) : Finset ℕ :=
  (localJ N I).filter fun n => Int.ModEq (r : ℤ) (n : ℤ) a

def discreteBVNorm (J : Finset ℕ) (w : ℕ → ℂ) : ℝ :=
  ((J.sup fun n => NNNorm.nnNorm (w n) : NNReal) : ℝ) +
    (eVariationOn w (J : Set ℕ)).toReal

def localAdmissible (B : ℝ) (N r : ℕ) (I : LocalRealInterval) : Prop :=
  3 ≤ N ∧ 1 ≤ r ∧ 1 ≤ I.lower ∧ I.upper ≤ (N : ℝ) ∧
    0 < I.length ∧ (N : ℝ) * (r : ℝ) / I.length ≤ logScale N ^ B

def localSiftHeight (N : ℕ) (α : ℝ) : ℝ :=
  if α = 0 then 1 else Real.exp (logScale N ^ α)

def localCompatible (N r : ℕ) (a : ℤ) (y : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ r → (p : ℝ) ≤ y → ¬ (p : ℤ) ∣ (N : ℤ) - a

def localDensity (N r : ℕ) (a : ℤ) (y : ℝ) : ℝ :=
  if localCompatible N r a y then
    ∏ p ∈ (Finset.Icc 2 ⌊y⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ N * r),
      (1 - 1 / ((p : ℝ) - 1))
  else 0

def localRoughMangoldt (N r : ℕ) (a : ℤ) (I : LocalRealInterval)
    (w : ℕ → ℂ) (f : ArithmeticFunction ℤ) (y : ℝ) : ℂ :=
  ∑ n ∈ localAP N r a I,
    (ArithmeticFunction.vonMangoldt n : ℂ) * roughCoeff f y (N - n) * w n

def localRoughPrime (N r : ℕ) (a : ℤ) (I : LocalRealInterval)
    (w : ℕ → ℂ) (f : ArithmeticFunction ℤ) (y : ℝ) : ℂ :=
  ∑ n ∈ (localAP N r a I).filter Nat.Prime, roughCoeff f y (N - n) * w n

def localMoebiusChowla (N r : ℕ) (a : ℤ) (I : LocalRealInterval)
    (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ localAP N r a I,
    (ArithmeticFunction.moebius n : ℂ) *
      (ArithmeticFunction.moebius (N - n) : ℂ) * w n

def localL1Scale (Bα ε S : ℝ) (N r : ℕ) (a : ℤ)
    (I : LocalRealInterval) : ℝ :=
  I.length / (r.totient : ℝ) * localDensity N r a (localSiftHeight N Bα) *
      logScale N ^ (-(1 / 2 - Bα) + ε) +
    I.length * logScale N ^ (-S)

structure LocalCorrelationSignatures : Prop where
  unit_rough_prime_reflection : DirichletGRH →
    ∀ B α ε S : ℝ, 0 ≤ α → α < 1 / 2 → 0 < ε → ε < 1 / 2 - α → 0 < S →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N r : ℕ) (a : ℤ) (I : LocalRealInterval) (w : ℕ → ℂ)
        (f : ArithmeticFunction ℤ), localAdmissible B N r I →
        Nat.Coprime a.natAbs r → IsParitySign f →
        let Vw := discreteBVNorm (localJ N I) w
        let y := localSiftHeight N α
        let scale := localL1Scale α ε S N r a I
        ‖localRoughMangoldt N r a I w f y‖ ≤ C * Vw * scale ∧
          ‖localRoughPrime N r a I w f y‖ ≤ C * Vw * scale / logScale N
  nonunit_rough_prime_reflection :
    ∀ (N r : ℕ) (a : ℤ) (I : LocalRealInterval) (w : ℕ → ℂ)
      (f : ArithmeticFunction ℤ) (y : ℝ), 3 ≤ N → 1 ≤ r →
      1 < a.natAbs.gcd r → IsParitySign f →
      let Vw := discreteBVNorm (localJ N I) w
      ‖localRoughMangoldt N r a I w f y‖ ≤ Vw * logScale N ∧
        ‖localRoughPrime N r a I w f y‖ ≤ Vw
  nonunit_distinct_prime_divisors_zero :
    ∀ (N r p p' : ℕ) (a : ℤ) (I : LocalRealInterval) (w : ℕ → ℂ)
      (f : ArithmeticFunction ℤ) (y : ℝ), p.Prime → p'.Prime → p ≠ p' →
      p ∣ a.natAbs.gcd r → p' ∣ a.natAbs.gcd r →
      localRoughMangoldt N r a I w f y = 0 ∧ localRoughPrime N r a I w f y = 0
  forced_rough_obstruction_zero :
    ∀ (N r : ℕ) (a : ℤ) (I : LocalRealInterval) (w : ℕ → ℂ)
      (f : ArithmeticFunction ℤ) (y : ℝ), ¬ localCompatible N r a y →
      localRoughMangoldt N r a I w f y = 0 ∧ localRoughPrime N r a I w f y = 0
  compatible_zero_density_two_power_support :
    ∀ (N r : ℕ) (a : ℤ) (I : LocalRealInterval) (y : ℝ), Nat.Coprime a.natAbs r →
      localCompatible N r a y → localDensity N r a y = 0 →
      ∀ n ∈ localAP N r a I, ArithmeticFunction.vonMangoldt n ≠ 0 →
        RoughPrimeParity.IsRough y (N - n) → ∃ j : ℕ, 0 < j ∧ n = 2 ^ j
  rough_density_bound :
    ∀ B : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (N r : ℕ) (a : ℤ) (I : LocalRealInterval) (y : ℝ),
        localAdmissible B N r I → Nat.Coprime a.natAbs r → 1 < y →
        localDensity N r a y ≤ C * (1 + Real.log (logScale N)) / Real.log y
  relative_rough_prime_reflection : DirichletGRH →
    ∀ B α ε : ℝ, 0 < α → α < 1 / 2 → 0 < ε → ε < 1 / 2 - α →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N r : ℕ) (a : ℤ) (I : LocalRealInterval) (w : ℕ → ℂ)
        (f : ArithmeticFunction ℤ), localAdmissible B N r I →
        Nat.Coprime a.natAbs r → IsParitySign f →
        let Vw := discreteBVNorm (localJ N I) w
        let y := localSiftHeight N α
        let scale := I.length / ((r.totient : ℝ) * Real.log y) *
          logScale N ^ (-(1 / 2 - α) + ε)
        ‖localRoughMangoldt N r a I w f y‖ ≤ C * Vw * scale ∧
          ‖localRoughPrime N r a I w f y‖ ≤ C * Vw * scale / logScale N
  reflected_moebius_chowla : DirichletGRH →
    ∀ B ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (N r : ℕ) (a : ℤ) (I : LocalRealInterval) (w : ℕ → ℂ),
        localAdmissible B N r I →
        ‖localMoebiusChowla N r a I w‖ ≤ C * discreteBVNorm (localJ N I) w *
          (I.length / (r : ℝ)) * logScale N ^ (-1 + ε)
  reflected_moebius_chowla_square_zero :
    ∀ (N r p : ℕ) (a : ℤ) (I : LocalRealInterval) (w : ℕ → ℂ),
      p.Prime → p ^ 2 ∣ N → p ^ 2 ∣ r → p ^ 2 ∣ a.natAbs →
      localMoebiusChowla N r a I w = 0
```

联合局部化用实区间端点及其开闭标记生成整数支撑，先形成整个反射区间上的离散权范数，再应用余类筛选。`LocalCorrelationSignatures` 分别给出 (L.1)、(L.2) 及局部密度为零、非单位类和共同平方因子的边界结论。

`dirichletLInverse` 直接取 Mathlib 的 `DirichletCharacter.LFunction` 的倒数，并在主特征的极点处赋值为零。`InverseLInput` 同时记录绝对收敛区的实际 Dirichlet 级数、正则点的乘积恒等式和逆 \(L\) 的增长界。`TwistedPrefixInput` 的系数为实际 Möbius 或 Liouville 函数。锐端点由整数下取整或实区间的开闭标记给出，任意余类的权估计使用该整数支撑上的上确界加全变差。

`TwistedHistoryInput` 以 Paper 4 的盒、活跃素数块、实际倒数质量和 dyadic 权定义二次型。第一系数含 §6.1 的附加特征，盒的下界为 \(Q/(4L^{\mathtt{trimPower}})\)，而相位可取至任意固定幂的高度。用 \(\log Q/\log N\to1\) 记录近全尺度条件，二次型常数在盒族之前选定。外层有限和涵盖所有可能的整数商，因为有贡献的 \(A\ge1\) 且 \(mn\le4X_b\)。

```lean
def dirichletLInverse (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 ∧ s = 1 then 0 else (DirichletCharacter.LFunction χ s)⁻¹

structure InverseLInput : Prop where
  euler_series (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
      (hs : 1 < s.re) :
      DirichletCharacter.LFunction χ s = LSeries (fun n : ℕ => χ (n : ZMod q)) s
  reciprocal_identity (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
      (hs : 1 / 2 < s.re) (hregular : s ≠ 1 ∨ χ ≠ 1) :
      DirichletCharacter.LFunction χ s * dirichletLInverse q χ s = 1
  principal_extension (q : ℕ) [NeZero q] :
      dirichletLInverse q (1 : DirichletCharacter ℂ q) 1 = 0
  power_bound :
    ∀ K η ν : ℝ, 0 < K → 0 < η → 0 < ν → ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ),
        3 ≤ Z → (q : ℝ) ≤ Z ^ K → |t| + 3 ≤ Z ^ K →
        1 / 2 + η ≤ σ → σ ≤ 2 →
        ‖dirichletLInverse q χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * Z ^ ν

def logTwist (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))

def parityCharacterPrefix {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f : ArithmeticFunction ℤ) (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n : ℂ) * χ (n : ZMod q) * logTwist t n

def parityResidueSum (f : ArithmeticFunction ℤ) (t : ℝ) (q : ℕ) (a : ℤ)
    (J : Finset ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ n ∈ J.filter (fun n : ℕ => Int.ModEq (q : ℤ) (n : ℤ) a),
    (f n : ℂ) * logTwist t n * w n

structure TwistedPrefixInput : Prop where
  character_prefix :
    ∀ K ε : ℝ, 0 < K → 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q)
        (f : ArithmeticFunction ℤ) (t M x : ℝ),
        3 ≤ Z → 0 < q → (q : ℝ) ≤ Z ^ K → |t| + 3 ≤ Z ^ K →
        1 ≤ M → M ≤ 2 * Z → x ≤ 2 * M → IsParitySign f →
        ‖parityCharacterPrefix χ f t x‖ ≤ C * M ^ (1 / 2 : ℝ) * Z ^ ε
  residue_bv :
    ∀ K ε : ℝ, 0 < K → 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (Z : ℝ) (q : ℕ) (a : ℤ) (f : ArithmeticFunction ℤ)
        (t M : ℝ) (I : LocalRealInterval) (w : ℕ → ℂ),
        3 ≤ Z → 0 < q → (q : ℝ) ≤ Z ^ K → |t| + 3 ≤ Z ^ K →
        1 ≤ M → M ≤ 2 * Z → IsParitySign f →
        let J := localIntegerPoints I 1 ⌊2 * M⌋₊
        let scale := C * discreteBVNorm J w * M ^ (1 / 2 : ℝ) * Z ^ ε
        ‖parityResidueSum f t q a J w‖ ≤ scale ∧
          ‖parityResidueSum f t q a J (fun n => (Real.log (n : ℝ) : ℂ) * w n)‖ ≤
            scale * Real.log (2 * M)

def localUnitMangoldt (N m : ℕ) (c : ℤ) (I : LocalRealInterval) : ℝ :=
  ∑ n ∈ (localIntegerPoints I 1 N).filter (fun n : ℕ => Int.ModEq (m : ℤ) (n : ℤ) c),
    ArithmeticFunction.vonMangoldt n

structure PrimeAPSharpIntervalInput : Prop where
  unit_class_bound :
    ∀ K : ℝ, 0 < K → ∃ C CK : ℝ, 0 < C ∧ 0 < CK ∧
      ∀ (N m : ℕ) (c : ℤ) (I : LocalRealInterval),
        3 ≤ N → 1 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ K → Nat.Coprime c.natAbs m →
        1 ≤ I.lower → I.lower ≤ I.upper → I.upper ≤ (N : ℝ) →
        |localUnitMangoldt N m c I - I.length / (m.totient : ℝ)| ≤
          C * (N : ℝ) ^ (3 / 4 : ℝ) * logScale N ^ CK

structure TwistedHistoryParameters where
  δ : ℝ
  α : ℝ
  β : ℝ
  ζ : ℝ
  iota : ℝ
  varrho : ℝ
  saving : ℝ
  coeffPower : ℝ
  phasePower : ℝ
  modulusPower : ℝ
  trimPower : ℝ
  weightBound : ℝ
  secondBound : ℝ
  labelLower : ℝ
  labelUpper : ℝ
  cutoff : ℝ → ℝ

def TwistedHistoryParameters.Admissible (P : TwistedHistoryParameters) : Prop :=
  0 < P.δ ∧ 0 < P.α ∧ P.α < P.β ∧ P.β < P.ζ ∧ P.ζ < 1 ∧
    0 < P.iota ∧ P.β + P.iota < P.varrho ∧ P.varrho + P.β + P.iota < 1 ∧
    0 < P.saving ∧ 0 < P.coeffPower ∧ 0 < P.phasePower ∧
    0 ≤ P.modulusPower ∧ 0 < P.trimPower ∧
    0 < P.weightBound ∧ 0 < P.secondBound ∧ 0 < P.labelLower ∧ 0 < P.labelUpper ∧
    ContDiff ℝ ⊤ P.cutoff ∧ Antitone P.cutoff ∧
    (∀ x ≤ 1, P.cutoff x = 1) ∧ (∀ x ≥ 2, P.cutoff x = 0)

structure TwistedHistoryBox (k : ℕ) where
  ambient : ℕ
  reflection : ℕ
  mScale : ℝ
  bScale : ℝ
  labelScale : ℝ
  blockLog : Fin k → ℝ
  twistModulus : ℕ
  twist : DirichletCharacter ℂ twistModulus
  phase : ℝ
  weight : ℕ → ℂ
  secondCoeff : ℕ → ℂ

def historyIntegerBox (U : ℝ) : Finset ℕ := Finset.Icc (⌊U⌋₊ + 1) ⌊2 * U⌋₊

def historyPrimeBlock {k : ℕ} (F : TwistedHistoryBox k) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 2 ⌊Real.exp (2 * F.blockLog i)⌋₊).filter fun p =>
    p.Prime ∧ Real.exp (F.blockLog i) < (p : ℝ) ∧ ¬ p ∣ F.ambient

def historyMass {k : ℕ} (F : TwistedHistoryBox k) : ℝ :=
  ∏ i : Fin k, ∑ p ∈ historyPrimeBlock F i, (p : ℝ)⁻¹

def historyLabels {k : ℕ} (F : TwistedHistoryBox k) : Finset ℕ :=
  (Finset.Icc 1 ⌊4 * F.labelScale⌋₊).filter fun A =>
    ∃ p : Fin k → ℕ, (∀ i, p i ∈ historyPrimeBlock F i) ∧ A = ∏ i, p i

def historyLabelWeight (P : TwistedHistoryParameters) (Y : ℝ) (A : ℕ) : ℝ :=
  P.cutoff ((A : ℝ) / (2 * Y)) - P.cutoff ((A : ℝ) / Y)

def historyProductScale {k : ℕ} (F : TwistedHistoryBox k) : ℝ := F.mScale * F.bScale

def historyFirstCoeff {k : ℕ} (P : TwistedHistoryParameters)
    (F : TwistedHistoryBox k) (m : ℕ) : ℂ :=
  if Nat.Coprime m F.ambient then
    roughCoeff ArithmeticFunction.moebius (Real.exp (logScale F.ambient ^ P.ζ)) m *
      logTwist F.phase m * F.twist (m : ZMod F.twistModulus) * F.weight m
  else 0

def historyBoxAdmissible {k : ℕ} (P : TwistedHistoryParameters)
    (F : TwistedHistoryBox k) : Prop :=
  let L := logScale F.ambient
  let X := historyProductScale F
  3 ≤ F.ambient ∧ 1 ≤ F.reflection ∧ F.reflection ∣ F.ambient ∧
    (F.ambient : ℝ) ^ P.δ ≤ F.mScale ∧ (F.ambient : ℝ) ^ P.δ ≤ F.bScale ∧
    (F.reflection : ℝ) / (4 * L ^ P.trimPower) ≤ X ∧ X ≤ (F.reflection : ℝ) ∧
    1 ≤ F.twistModulus ∧ (F.twistModulus : ℝ) ≤ L ^ P.modulusPower ∧
    |F.phase| ≤ (F.ambient : ℝ) ^ P.phasePower ∧
    discreteBVNorm (historyIntegerBox F.mScale) F.weight ≤ P.weightBound ∧
    (∀ n, ‖F.secondCoeff n‖ ≤ P.secondBound * L ^ P.coeffPower) ∧
    (∀ n, n ∉ historyIntegerBox F.bScale ∨ ¬ Nat.Coprime n F.reflection →
      F.secondCoeff n = 0) ∧
    (∀ i : Fin k, (i.val = 0 → L ^ P.α ≤ F.blockLog i) ∧
      F.blockLog i ≤ P.labelUpper * L ^ P.β) ∧
    (∀ i j : Fin k, i.val + 1 = j.val → 8 * F.blockLog i ≤ F.blockLog j) ∧
    1 ≤ F.labelScale ∧ (∃ j : ℤ, F.labelScale = (2 : ℝ) ^ j) ∧
    P.labelLower * L ^ P.α ≤ Real.log F.labelScale ∧
      Real.log F.labelScale ≤ P.labelUpper * L ^ P.β ∧ 0 < historyMass F

def twistedHistorySum {k : ℕ} (P : TwistedHistoryParameters) (F : TwistedHistoryBox k)
    (q₀ : ℤ) : ℂ :=
  ∑ m ∈ historyIntegerBox F.mScale, ∑ n ∈ historyIntegerBox F.bScale,
    ∑ A ∈ historyLabels F,
      if (m : ℤ) * (n : ℤ) + (A : ℤ) * q₀ = (F.reflection : ℤ) then
        (historyLabelWeight P F.labelScale A : ℂ) * historyFirstCoeff P F m * F.secondCoeff n
      else 0

def twistedHistoryEnergy {k : ℕ} (P : TwistedHistoryParameters)
    (F : TwistedHistoryBox k) : ℝ :=
  let maxQuot : ℤ := (F.reflection + ⌊4 * historyProductScale F⌋₊ : ℕ)
  (historyMass F ^ (2 : ℕ))⁻¹ *
    ∑ q₀ ∈ Finset.Icc (-maxQuot) maxQuot, ‖twistedHistorySum P F q₀‖ ^ (2 : ℕ)

def TwistedHistoryInput : Prop :=
  DirichletGRH → ∀ P : TwistedHistoryParameters, P.Admissible →
    ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 < C ∧
      ∀ boxes : ℕ → TwistedHistoryBox k,
        Tendsto (fun j => (boxes j).ambient) atTop atTop →
        Tendsto (fun j => logScale (boxes j).reflection / logScale (boxes j).ambient)
          atTop (𝓝 1) →
        (∀ᶠ j in atTop, historyBoxAdmissible P (boxes j)) →
        ∀ᶠ j in atTop, twistedHistoryEnergy P (boxes j) ≤
          C * historyProductScale (boxes j) * (boxes j).labelScale *
            logScale (boxes j).ambient ^ (-P.saving)

structure Paper5AnalyticInputs : Prop where
  inverse_l : DirichletGRH → InverseLInput
  twisted_prefix : DirichletGRH → TwistedPrefixInput
  prime_ap_sharp : DirichletGRH → PrimeAPSharpIntervalInput
  twisted_history : TwistedHistoryInput
```

```lean
end
end FareyGoldbach.Paper5
```
