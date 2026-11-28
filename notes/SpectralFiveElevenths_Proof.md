# 拆模后三线性 Möbius–Kloosterman 和的 \(5/11\) 阈值

## 1. 定理、记号和解析输入

记 \(e(z)=\exp(2\pi i z)\)、\(e_c(z)=e(z/c)\)。模 \(c\) 的单位 \(n\) 的逆元记为 \(\bar n\)。采用
\[
 S(m,n;c)=\sum_{\substack{y\bmod c\\(y,c)=1}} e_c(m\bar y+ny),
 \qquad \widehat w(\xi)=\int_{\mathbb R}w(v)e(-v\xi)\,dv .
\tag{1.1}
\]
模数为 1 时剩余类和按单项和理解。符号 \(\asymp\) 的比例常数固定，带尺度的光滑权支撑在这类固定比例盒内。若盒的端点另外作尖锐截断，§2 给出所用的处理方式。

**定理 1.** 设 \(5/11<\theta\le6/13\)，\(x=1-\theta\)，\(X=N^x\)，\(1\le J\le X^2/N\)。对任意固定光滑权 \(\Phi\) 和有界复系数 \(\beta_b\)，
\[
 \left|\sum_{\substack{a,b\asymp X\\(a,b)=1}}\mu(a)\beta_b
 \sum_{|h|\asymp J}\Phi(a/X,b/X,h/J)e_b(Nh\bar a)\right|
 \ll_{\Phi,\theta,\varepsilon}\|\beta\|_\infty X^2 N^{-\sigma(\theta)+\varepsilon},
 \qquad \sigma(\theta)=\frac{11\theta-5}{8}.
\tag{1.2}
\]
证明对所有正整数 \(N\) 一致。对 \(N=1\) 直接用固定支撑内的有限项估计。以下取 \(N\ge2\)。

**定理 2.** 固定 \(f_0\in C_c^\infty((0,1))\)，定义
\[
 \Lambda_{\le Y}(n)=-\sum_{\substack{v\mid n\\v\le Y}}\mu(v)\log v,\qquad
 \mathcal R_{Y,Z}(N)=\sum_{n=1}^{N-1} f_0(n/N)\Lambda_{\le Y}(n)\Lambda_{\le Z}(N-n).
\tag{1.3}
\]
在 RH 下，取 \(Y=Z=N^{1-\theta}\)，其中 \(5/11<\theta\le6/13\)。则
\[
 \mathcal R_{Y,Z}(N)=N\widehat f_0(0)\mathfrak S(N)
     +O_{f_0,\theta,\varepsilon}(N^{1-\sigma(\theta)+\varepsilon}),
 \qquad
 \mathfrak S(N)=
 \prod_{\ell\mid N}(1-\ell^{-1})^{-1}
 \prod_{\ell\nmid N}\left(1-\frac1{(\ell-1)^2}\right).
\tag{1.4}
\]
两个乘积按素数取，因而奇数 \(N\) 的乘积含零因子。对任意固定且足够小的 \(\eta>0\)，可取 \(Y=Z=N^{6/11-\eta}\)，此时 \(\sigma=11\eta/8\)。式 (1.3) 的对象是尖锐截断除数相关。

本文调用 Weil–Estermann 完全和界、同尖点 Kuznetsov 公式、Deshouillers–Iwaniec 固定指标和谱大筛估计、旧形式正交基公式、Kim–Sarnak 的例外谱参数界以及 RH 下的 Littlewood–Mertens 界。谱输入的归一化和引理编号在 §4 列出。所有尺度和行指数均以环境整数 \(N\) 为底，包括相位乘数约化为 \(N/d_0\) 的情形。任一固定次数的二进分块、约数界及对数因子由 \(N^\varepsilon\) 支付。对任意预先指定的最终 \(\varepsilon>0\)，这一记号中的各次损失都按有限调用次数分配更小的指数。

## 2. 换位、权重及 Type I

### 2.1 矩形模型

设 \(P_*\) 是正整数，\(P_*\le N\)。换位后的外变量长 \(A\)，Möbius 分母长 \(B\)，频率长 \(J\ge1\)。记
\[
 a_0=\log_N A,\quad b_0=\log_N B,\quad p=\log_N P_*,\quad
 c=a_0+b_0-p,\quad j=\log_N J,\quad H=AB/P_* .
\tag{2.1}
\]
在矩形中允许共同的筛选 \((a,d_0)=(b,d_0)=1\)，其中 \(d_0\mid N\)，还可允许 \(a,b\) 的尖锐截断。原和的 \(\mu\) 落在分子变量。若 \((v,w)=1\)，则 \(v\bar v+w\bar w\equiv1\pmod{vw}\)，其中 \(\bar v\) 模 \(w\)、\(\bar w\) 模 \(v\)。确实在模 \(v\) 和模 \(w\) 该式各余 1，再用互素性。于是
\[
 e_w(P_* h\bar v)=e_v(-P_*h\bar w)\,e(P_*h/(vw)).
\tag{2.2}
\]
更名后令 \(a=w,\ b=v\)。第二个因子在正尺度坐标下为 \(e((P_*J/(AB))z/(xy))\)，整个权仍有固定紧支撑。对任一固定阶导数，当 \(P_*J/(AB)\ll1\) 时导数一致有界，当该比值 \(\ll N^\kappa\) 时导数至多为 \(O_i(N^{O_i(\kappa)})\)。绝对值估计允许把总相位乘数的负号保留至谱公式，也可用 \(h\mapsto-h\) 吸收。以下写正乘数。

**分离。** 先按 \(h\) 的两符号拆开，在 \((\log x,\log y,\log |z|)\) 使用 Fourier 反演。紧支撑和分部积分给变换的 \(L^1\) 范数由固定有限个导数控制，例如分别用 \((1-\partial_i^2)^2\)。模数写成 \(b=dm\) 后，\(\exp(2\pi i\xi\log(b/B))\) 等于三个模长为 1 的因子的积，分别依赖 \(d,m,B\)。因此 \(d,m,a,h\) 的扭转可并入各自系数。分离之前先固定各变量的盒，分离后不需要对这些单位扭转求导。

若需 \(b\le L\) 的精确整数截断，令 \(L_0=\lfloor L\rfloor\)。当端点穿过 \(b\asymp B\) 的盒时，在 \(\log(b/B)\) 上以 \(\log((L_0+1/2)/B)\) 为中心、以 \(c_1/B\) 为半宽放置光滑阶跃，其中 \(c_1>0\) 固定且充分小。相邻整数 \(L_0,L_0+1\) 都在过渡区之外。再乘固定紧支撑乘子，等于原截断在盒内每个整数点的值。所得函数 \(I\) 有 \(\|I\|_1+\|I'\|_1\ll1,\ \|I''\|_1\ll B\)，所以
\[
 |\widehat I(\xi)|\ll \min(1,|\xi|^{-1},B|\xi|^{-2}),\qquad
 \|\widehat I\|_1\ll\log(2B).
\tag{2.3}
\]
端点在盒外时函数可取常值于盒内。先分离原光滑权，再另用 (2.3) 分离阶跃，避免对极窄阶跃求高阶导数。Type II 所用光滑包络只需覆盖各单变量盒。Type I 保留尖锐区间，用下面的区间补全。外层 \(a\) 的任何截断也可直接并入有界系数。

### 2.2 双截断恒等式

以 \(*\) 记 Dirichlet 卷积，\(\mathbf 1(n)=1\)，\(\delta_1\) 为单位元。为避免与 §3 的重数 \(R\) 混用，此处把短截断写成 \(L=N^r\)。令 \(u=\mu\,1_{n\le L}\)，\(v=\mu-u\)。由 \(\mu*\mathbf 1=\delta_1\) 得
\[
 v*v*\mathbf 1
 =\mu*\mu*\mathbf 1-2\mu*u*\mathbf 1+u*u*\mathbf 1
 =\mu-2u+u*u*\mathbf 1 .
\tag{2.4}
\]
因此 \(\mu=2u-u*u*\mathbf 1+v*v*\mathbf 1\)。取 \(0<r\le b_0/3\)。所用范围中 \(B/L\) 是一致的正幂，所以 \(2u\) 在 \(b\asymp B\) 消失，有限的小 \(N\) 可放入常数。将 \(u*u*\mathbf 1\) 按 \(d\le L\) 和 \(L<d\le L^2\) 分开。前者的长系数为 \(\mathbf 1(m)\)。后者有 \(m\gg B/L^2\ge L\)（允许固定比例常数）。在 \(v*v*\mathbf 1\) 中写成 \(v(d)(v*\mathbf 1)(m)\)，两个因子都超过 \(L\)。这些系数至多为约数函数。

对于两个 Type II 项，先按 \(d\le C_1\sqrt B\) 或 \(d>C_1\sqrt B\) 切分，选择 \(C_1^2\) 至少为 \(b/B\) 的支撑上界。后一分支中 \(m\le C_1\sqrt B\)，交换 \(d,m\) 的名称与系数。原来 \(d>C_1\sqrt B\) 的筛选现为长变量上的单变量条件。这样保留了系数乘积。两因子二进分块后，短长度 \(D=N^t\)、长长度 \(M\asymp B/D\)，满足
\[
 r\le t\le b_0/2
\tag{2.5}
\]
至多带 \(O(1/\log N)\) 端点偏移。可把 \(M\) 的标度取为 \(B/D\)，实际支撑常数随之改变。两因子另带的 \((dm,d_0)=1\) 正好分解为 \((d,d_0)=(m,d_0)=1\)。这一分解不需要 \(d,m\) 互素，也不需要各卷积项逐项平方自由。

### 2.3 Type I 的两行

先给出所用的补全。对非零整数 \(L_1\) 和 \(Y\ge1\)，
\[
 \sum_{n\asymp Y}(n,L_1)\ll Y\tau(|L_1|).
\tag{2.6}
\]
由 \((n,L_1)=\sum_{\ell\mid(n,L_1)}\varphi(\ell)\) 及 \(n\le C Y\) 得 \(\sum_{\ell\mid L_1,\ \ell\le CY}\varphi(\ell)CY/\ell\le CY\tau(|L_1|)\)。同一证明给 \(\sum_{n\asymp Y}(n,L_1)/n\ll\tau(|L_1|)\)。只要区间内有正整数，固定常数以下的尺度也可包含在隐含常数中。

对任意有限整数区间 \(I\)，对单位的周期函数作模 \(q\) Fourier 反演，零频为 \((\#I/q)c_q(U_1)\)，其中 \(c_q(U_1)=S(U_1,0;q)\)。在素数幂 \(\ell^e\) 上，完整剩余类和减去 \(\ell\) 的倍数剩余类和，给
\[
 c_{\ell^e}(U_1)=\ell^e1_{\ell^e\mid U_1}-\ell^{e-1}1_{\ell^{e-1}\mid U_1}.
\]
其绝对值至多为 \((\ell^e,U_1)\)。中国剩余定理把一般 \(q\) 的和分解为这些素数幂和，局部的单位乘子不改变该公因子，故 \(|c_q(U_1)|\le(q,U_1)\)。非零频的区间系数为 \(q^{-1}\sum_{m\in I}e_q(-km)\)。有限等比和及 \(|1-e_q(k)|\gg |k|/q\) 给 \(O(1/|k|)\)，取 \(0<|k|\le q/2\) 的一套代表。调用 \(|S(U_1,k;q)|\le\tau(q)q^{1/2}(q,U_1,k)^{1/2}\)，并用
\[
 \sum_{1\le |k|\le q/2}\frac{(q,U_1,k)^{1/2}}{|k|}
 \le 2\sum_{\ell\mid q}\ell^{1/2}
             \sum_{\substack{k\le q/2\\\ell\mid k}}\frac1k
 \ll \tau(q)\log(2q),
\tag{2.7}
\]
得到 \(O_\varepsilon(q^{1/2+\varepsilon})\) 的非零频误差。对光滑权和尖锐区间的乘积作离散分部求和，乘上的是光滑权的上确界加总变差。若长变量尺度为 \(Y\)，零频仍是 \(O((Y/q)(q,U_1))\) 乘该权范数。该公式容许 \(Y\) 在 \(q\) 的任一侧。完全和界的合数版本见 Weil–Estermann。 [Estermann，On Kloosterman's sum](https://doi.org/10.1112/S0025579300002187)

Type I 固定 \((a,d,h)\) 后对 \(m\) 估计，只有 \((a,d)=1\) 才有贡献。再用一次 (2.2)，相位为 \(e_a(\mp P_*h\bar d\bar m)\)，补偿相位并入长变量的光滑权。其尺度导数由 \(P_*J/(AB)\ll N^\kappa\) 控制。若有 \((m,d_0)=1\)，展开 \(\sum_{\ell\mid(m,d_0)}\mu(\ell)\)，代 \(m=\ell w\)，\(w\) 的尺度变为 \(Y=B/(d\ell)\)。由于外层 \((a,d_0)=1\)，\(\ell\) 是模 \(a\) 的单位。新逆元系数的模 \(a\) 公因子仍为 \((a,P_*h)\)，且 \(Y\le B/d\)。归一化坐标 \(w/Y\) 与 \(m/(B/d)\) 相同，故尺度导数和变差的界不变。

由 (2.6) 对 \(a\) 平均，零频总和至多 \(N^{\varepsilon+O(\kappa)}JB\sum_{d\le L}d^{-1}\)。非零频对每一组固定 \((a,d,h,\ell)\) 至多为 \(N^{\varepsilon+O(\kappa)}\sqrt A\)，总和至多 \(N^{\varepsilon+O(\kappa)} A L J\sqrt A\)。约数系数与 \(\ell\mid d_0\) 均已计入 \(N^\varepsilon\)。以 \(AB\) 归一化，Type I 的两行依次为
\[
 I_0=j-a_0,\qquad I_1=j+r+a_0/2-b_0 .
\tag{2.8}
\]

## 3. 因子模 Cauchy–Schwarz、Poisson 与初等项

### 3.1 同一最大公因子的分组

在一个 Type II 块和一次权重分离中，把外层 \(a,m\) 的系数写成 \(\alpha_a,\beta_m\)，把内层 \(d,h\) 的系数写成 \(\gamma_d,w_h\)。先除去 \(\|\beta\|_\infty\)，若其为零则原和为零。卷积系数、除数对数及有界筛选可按 \(N^\varepsilon\) 计。这里 \(\beta_m\) 只是拆分后的长因子系数，原来的 \(\beta_b\) 已经成为 \(\alpha_a\) 的一部分。

在做 Cauchy–Schwarz 之前按 \(s=(d,P_*)\) 作有限分组，令 \(P=P_*/s\)，\(d=sd'\)。对每个素数 \(\ell\)，\(v_\ell(s)=\min(v_\ell(d),v_\ell(P_*))\)，于是 \(d'\) 与 \(P\) 的 \(\ell\)-进阶中至少一个为零。平方展开时两因子在同一个 \(s\) 组，所以 \((d_1',P)=(d_2',P)=1\)。对 \(q=[d_1',d_2']\) 有 \(v_\ell(q)=\max(v_\ell(d_1'),v_\ell(d_2'))\)，故
\[
 (P,q)=1 .
\tag{3.1}
\]
这里允许 \(d_i\) 和 \(P_*\) 含任意素数幂。若 \((a,sd'm)=1\)，同一逆元代表在模 \(d'm\) 仍是逆元，因而
\[
 e_{sd'm}(P_*h\bar a)=e_{d'm}(Ph\bar a).
\tag{3.2}
\]
原来的单位筛选分成共同的 \((a,s)=1\) 和内层的 \((a,d'm)=1\)。

把所有只依赖 \(a,m\) 的限制放在外系数中。其中包括 \((a,s)=1\) 和矩形中的 \((a,d_0)=(m,d_0)=1\)。对每个 \(s\)，Cauchy 给
\[
 |S_s|^2\ll N^\varepsilon AM
 \sum_{a,m} W_A(a/A)W_M(m/M)\left|
   \sum_{\substack{d'\asymp D/s,\ (sd',P_*)=s\\(a,d'm)=1}}
          \gamma_{sd'}\sum_{|h|\asymp J}w_h e_{d'm}(Ph\bar a)
 \right|^2,
\tag{3.3}
\]
其中 \(W_A,W_M\) 是固定非负光滑包络，在原盒上至少为 1。证明是先用 \(\sum_{a,m}|\alpha_a\beta_m|^2\ll AM N^\varepsilon\)，再扩大非负平方项的集合。扩大的 \(a\) 允许与 \(s\) 有公因子时，内层由 (3.2) 的右边定义，所需逆元只在 \(d'm\) 上。内层 \((sd',d_0)=1\) 仍在 \(\gamma_{sd'}\) 中。尖锐或迅速变化的外系数完全由第一因子控制，Poisson 则只对固定的 \(W_A\) 使用。

### 3.2 共同逆元和 \(h\) 对系数

设 \(D_s=D/s\)，\(g=(d_1',d_2')\)，\(d_1'=gu,\ d_2'=gv\)，\((u,v)=1\)。于是
\[
 q=guv,\qquad [d_1'm,d_2'm]=qm,\qquad
 \Delta=h_1v-h_2u.
\tag{3.4}
\]
公倍数等式逐素数成立，因为 \(\max(v_\ell(d_1')+v_\ell(m),v_\ell(d_2')+v_\ell(m))=\max(v_\ell(d_1'),v_\ell(d_2'))+v_\ell(m)\)。故 \((a,d_1'm)=(a,d_2'm)=1\) 等价于 \((a,qm)=1\)。同一个模 \(qm\) 逆元约化后，由 \(qm/(d_1'm)=v,\ qm/(d_2'm)=u\)，平方展开的相位恰为 \(e_{qm}(P\Delta\bar a)\)。这里 \(m\) 可以与 \(q\) 共享任意素因子。

令
\[
 T=D_s/g,\qquad V_0=JT,\qquad R=1+J/T,\qquad
 A_\Delta=\sum_{h_1v-h_2u=\Delta}w_{h_1}\overline{w_{h_2}} .
\tag{3.5}
\]
频率系数已归一化为模长 \(\ll1\)。若一对解与另一对解相减，\(v(h_1-\tilde h_1)=u(h_2-\tilde h_2)\)。由 \((u,v)=1\) 得差为 \(k(u,v)\)，\(k\in\mathbb Z\)。两坐标都在长度 \(O(J)\) 的盒中，故每纤维至多 \(O(1+J/\max(u,v))=O(R)\) 个解。所有 \(\Delta\) 满足 \(|\Delta|\ll V_0\)。写 \(r_\Delta\) 为实际原像数，则 \(|A_\Delta|\ll r_\Delta\) 且 \(\sum_\Delta r_\Delta\ll J^2\)。对 \(V\ge1\) 的任一带号二进块 \(\Delta\asymp \pm V\)，
\[
 \sum_{\Delta\asymp\pm V}|A_\Delta|^2
   \ll R\sum_\Delta r_\Delta\ll RJ^2,\qquad
 \sum_{\Delta\asymp\pm V}|A_\Delta|^2\ll V R^2.
\tag{3.6}
\]
故 \(\|A_V\|_2\ll\min(J\sqrt R,\sqrt V R)\)。这一步保留了复系数 \(w_{h_1}\overline{w_{h_2}}\) 本身，原像计数只用于其范数。

### 3.3 Poisson 及两种零项

对每一对因子和 \(\Delta\)，模 \(qm\) 按剩余类 Poisson 得
\[
 \sum_{(a,qm)=1}W_A(a/A)e_{qm}(P\Delta\bar a)
 =\frac A{qm}\sum_{k\in\mathbb Z}
          \widehat W_A(kA/(qm))S(P\Delta,k;qm).
\tag{3.7}
\]
具体地，整数 \(a=a_1+qm\ell\) 的采样公式给 \(A/(qm)\) 和 \(e_{qm}(ka_1)\)，随后对单位 \(a_1\bmod qm\) 求和得到 (1.1)。令 \(C=qM\)，\(K=C/A\)。对任意固定小 \(\eta>0\)，在 \(|k|>KN^\eta\) 用 \(|S|\le qm\) 和 \(|\widehat W_A(z)|\ll_L(1+|z|)^{-L}\)。该尾对每个纤维至多为
\[
 O_L\!\left(A(1+K)N^{-(L-1)\eta}\right).
\tag{3.8}
\]
证明是把正负频分别用首项和单调积分上界。对所有尺度上有固定多项式个数的纤维求和并取足够大的 \(L\)，尾可任意小。若 \(KN^\eta<1\)，没有留下非零频。以下的非零 \(k\) 块均满足 \(1\le K'\ll KN^\eta\)。

**\(\Delta=0\)。** 在补全前直接估计 \(a\) 和 \(m\) 的和。对固定 \(g,u,v\)，等式 \(h_1v=h_2u\) 强制 \(h_1=uk,\ h_2=vk\)，其中 \(0<|k|\ll J/T\)。个数为 \(O(J/T)\)，该上界在 \(J/T\) 很小时也成立，因为没有允许的非零整数。对固定 \(g\)，因子对数至多 \(O((D_s/g)^2)\)。对 \(1\le g\ll D_s\) 求和至多为
\[
 \ll\sum_g (D_s/g)^2\,Jg/D_s\ll JD_s\log(2N).
\tag{3.9}
\]
(3.3) 的平方成本为 \(AM\)，展开后 \(a,m\) 的长度成本为 \(AM\)。用 \((AB)^2=(ADM)^2\) 归一化，得平方界 \(N^\varepsilon J/(sD)\)。三角求和 \(s\mid P_*\) 后的指数行是
\[
 F_{\mathrm{diag}}=(j-t)/2 .
\tag{3.10}
\]

**\(\Delta\ne0,\ k=0\)。** 由 (3.7) 和 Ramanujan 界，
\[
 \sum_{m\asymp M}\frac{|S(P\Delta,0;qm)|}{qm}
 \le \frac{(q,\Delta)}q\sum_{m\asymp M}\frac{(m,P\Delta)}m
 \ll N^\varepsilon\frac{(q,\Delta)}q .
\tag{3.11}
\]
第一步用 \((P,q)=1\) 及 \((qm,L)\le(q,L)(m,L)\)，第二步用 (2.6) 的带 \(1/m\) 版本和 \(P\Delta\ne0\)。又有
\[
 \frac{(q,\Delta)}q\le
 \frac{(g,\Delta)}g\frac{(u,h_1)}u\frac{(v,h_2)}v .
\tag{3.12}
\]
按 \(g\asymp G\) 二进分块后，先固定 \(u,v\asymp D_s/G\) 与 \(h_1,h_2\)。此时 \(\Delta\) 固定且非零，对 \(g\) 的和由 (2.6) 至多给 \(N^\varepsilon\)。再固定非零的 \(h_i\)，分别对 \(u\) 和 \(v\) 使用 (2.6) 的带 \(1/n\) 版本，至多为 \(N^\varepsilon\)。因此 (3.11) 在全部 \(d\) 对和 \(h\) 对上的和为 \(O(N^\varepsilon J^2)\)。Poisson 因子留一个 \(A\)，再乘 \(AM\) 并除以 \((AB)^2\)，得平方界 \(N^\varepsilon J^2/(D^2M)\)。这给出
\[
 F_0=j-t/2-b_0/2 .
\tag{3.13}
\]
两个估计都可独立对每个 \(s\) 取绝对值。求和仅用 \(\tau(P_*)\ll_\varepsilon N^\varepsilon\)。

## 4. 固定因子对的谱估计与 Kuznetsov 全谱

本节记 \(N\ge2\) 为统一的尺度参数，\(P,q\) 为互素正整数，\(q\mid c\) 是对完整 Kloosterman 和模数的限制。所有几何参数以及所用整数的绝对值为 \(N^{O(1)}\)。在本节中 \(n,k>0\)，先固定一组符号，用 \(S(-m,-n;c)=S(m,n;c)\) 化到 \(S(Pn,\varsigma k;c)\)，其中 \(\varsigma=\pm1\)。这个等式由对单位变量作 \(z\mapsto-z\) 得到。写 \(n\asymp V,\ k\asymp L,\ c\asymp C\)，三个区间均为固定比例区间，\(V,L\ge1\)。系数 \(a_n\) 任意，\(b_k\) 有界且归一为 \(|b_k|\le1\)。记 \(\nu=7/64\)。以下结论适用于 \(PVL/C^2\ll N^{O(\eta)}\)。

**固定因子对估计。** 对紧支光滑权 \(W(n/V,k/L,c/C)\)，有
\[
\begin{split}
&\left|\sum_{n,k}a_nb_k\sum_{q\mid c}
 W(n/V,k/L,c/C)S(Pn,\varsigma k;c)\right|\\
&\quad\ll_\varepsilon
 C N^\varepsilon\|a\|_2\sqrt L
 \left(1+\frac{\sqrt P}{q}\right)^{1/2}
 \left(1+\frac{VL}{q}\right)^{1/2}
 \left(1+\frac{C^2}{PVL}\right)^\nu .
\tag{Sp.1}
\end{split}
\]
推导中只用有限阶权函数半范数。保留常规谱尺度时，其代价为 \(M_\phi(1+|\log Y|)(1+Y)^{1+\varepsilon'}\)，其中 \(Y=4\pi\sqrt{PVL}/C\)，\(M_\phi\) 由 (Sp.3) 控制，且 \(0<\varepsilon'<1/2\) 可取足够小。因 \(Y,Y^{-1}\le N^{O(1)}\)，对数因子可由 \(N^\varepsilon\) 支付。在 §5.1 的保留块上 \(L=K'\)，由 \(V\ll V_0,\ K'\ll KN^\eta\) 及 (5.1) 得 \(Y^2=16\pi^2 PVK'/C^2\ll N^\eta PV_0K/C^2\ll N^{\kappa+\eta}\)。因此 \((1+Y)^{1+\varepsilon'}\ll N^{O(\kappa+\eta)}\)，连同 (Sp.3) 的半范数损失，按最终 \(\varepsilon\) 选小膨胀参数即可吸收。Poisson 公式中的 \(A/C\) 在 (Sp.1) 外面。

### 光滑权分离

写 \(u=n/V,\ v=k/L,\ w=c/C\)，\(Y=4\pi\sqrt{PVL}/C\)。取固定的 \(u,v\) 光滑截断，在系数支撑上等于 \(1\)，将其乘入 \(W\)。在正轴的固定比例盒中令
\[
F(u,v,z)=\frac{\sqrt{uv}}z W\!\left(u,v,\frac{\sqrt{uv}}z\right).
\]
由 \(u,v,w\asymp1\) 得 \(z\asymp1\)，所以可作紧支光滑延拓。尺度变量 \(\zeta=4\pi\sqrt{Pnk}/c\) 满足 \(z=\zeta/Y=\sqrt{uv}/w\)。特别地，\(F(u,v,\zeta/Y)=(c/C)W(u,v,c/C)\)。对 \(u,v\) Fourier 反演，定义
\[
\phi_{\xi,\xi'}(\zeta)=
\int_{\mathbb R^2}F(u,v,\zeta/Y)e(-u\xi-v\xi')\,du\,dv .
\]
于是 (Sp.1) 左边绝对值内的和等于
\[
C\int_{\mathbb R^2}\sum_{n,k}
(a_ne(n\xi/V))(b_ke(k\xi'/L))
\sum_{q\mid c}\frac{S(Pn,\varsigma k;c)}c
\phi_{\xi,\xi'}\!\left(\frac{4\pi\sqrt{Pnk}}c\right)
\,d\xi\,d\xi'.
\tag{Sp.2}
\]
在固定比例盒上，映射 \((u,v,z)\mapsto (u,v,\sqrt{uv}/z)\) 的任意固定阶导数有界。链式法则给出 \(\partial_\zeta^\ell=Y^{-\ell}\partial_z^\ell\)，再对 \(u,v\) 分部积分，任意固定 \(B,\ell\) 均有
\[
\left|\partial_\zeta^\ell\phi_{\xi,\xi'}(\zeta)\right|
\ll_{B,\ell}Y^{-\ell}
(1+|\xi|)^{-B}(1+|\xi'|)^{-B}\,
\max_{|\alpha|\le 2B+\ell+4}\|\partial^\alpha W\|_\infty .
\tag{Sp.3}
\]
若 \(W\) 含 Poisson 因子 \(\widehat w_a(\pm (L/K)v/w)\)，其中 \(K=C/A\)，每次求导至多增加一个 \(L/K\) 与一个 Schwartz 导数。因 \(v,w\asymp1\)，对任意 \(B'\) 仍有 \(\ll_{B',B,\ell}(1+L/K)^{-B'}\) 的余衰减。按 (3.8)，用平凡界 \(|S(m,n;c)|\le c\) 丢掉 \(|k|> KN^\eta\) 的尾部，损失可小于任意固定负幂。若 \(KN^\eta<1\)，没有保留的非零整数 \(k\)。对保留频率作二进分块，非空块均满足 \(L\ge1,\ L\ll KN^\eta\)。余下 \(k\) 与 \(\Delta'\) 均只有 \(O(\log(2N))\) 个 dyadic 块，并且 \(L/K\) 的 \(N^\eta\) 容差可以用 \(N^{O(\eta)}\) 追踪。式 (Sp.2) 中的 Fourier 相位模长为 \(1\)，不会增大任一系数范数或 \(|b_k|\)。 [Pascadi，预印本 v3，推论 16 证明](https://arxiv.org/html/2404.04239v3#S5.SS3)

### 尖点、归一化及带两种符号的迹公式

在 \(\Gamma_0(q)\) 上采用平凡中心特征。所有尖点都奇异。若尖点代表元为 \(\mathfrak a=a/c_a\)，取 \(\gamma_{\mathfrak a}\in{\rm SL}_2(\mathbb Z)\) 的第一列为 \((a,c_a)^\top\)，令
\[
w_{\mathfrak a}=\frac{q}{(q,c_a^2)},\qquad
\sigma_{\mathfrak a}=\gamma_{\mathfrak a}
\begin{pmatrix}\sqrt{w_{\mathfrak a}}&0\\0&1/\sqrt{w_{\mathfrak a}}\end{pmatrix}.
\]
确实，\(\gamma_{\mathfrak a}\left(\begin{smallmatrix}1&h\\0&1\end{smallmatrix}\right)\gamma_{\mathfrak a}^{-1}\) 的左下元为 \(-c_a^2 h\)，故最小的正整数平移宽度正是 \(w_{\mathfrak a}\)。取 \(\sigma_\infty=I\)。几何侧两端均用 \(\infty\)。此时矩阵的正左下元遍历 \(q\mathbb Z_{>0}\)，且 \(\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\) 的 \(a,d\) 模 \(c\) 互逆，因此所得是经典完整和，级别因子为 \(\mu(\infty)=1/q\)。

对尖点 \(\mathfrak a\)，令 \(\Gamma_{\mathfrak a}\) 为其稳定子。在 \(\Re z_0>1\)，尖点 Eisenstein 级数及其 Fourier 系数矩阵由
\[
\begin{split}
E_{\mathfrak a}(z;z_0)&=\sum_{\gamma\in\Gamma_{\mathfrak a}\backslash\Gamma_0(q)}
 \operatorname{Im}(\sigma_{\mathfrak a}^{-1}\gamma z)^{z_0},\\
\varphi_{\mathfrak a\mathfrak b}(n;z_0)
 &=\sum_{c>0}c^{-2z_0}\sum_{d\bmod c}^{(\mathfrak a,\mathfrak b)} e(nd/c)
\end{split}
\tag{Sp.4}
\]
给出。第二式的 \(c,d\) 取自 \(\sigma_{\mathfrak a}^{-1}\Gamma_0(q)\sigma_{\mathfrak b}\) 的底行，\(d\) 以模 \(c\) 为周期，每个底行剩余类只计一次。按右平移分组，非平凡项为 \(c^{-2z_0}y^{z_0}\sum_{\ell\in\mathbb Z}((x+d/c+\ell)^2+y^2)^{-z_0}\)。因此在 \(\mathfrak b\) 展开时，常数项系数矩阵的 \((\mathfrak a,\mathfrak b)\) 元为
\(\sqrt\pi\Gamma(z_0-1/2)\varphi_{\mathfrak a\mathfrak b}(0;z_0)/\Gamma(z_0)\)，另有 \(\mathbf1_{\mathfrak a=\mathfrak b}y^{z_0}\)。对 \(n\ne0\)，\(y^{1/2}K_{z_0-1/2}(2\pi|n|y)e(nx)\) 的系数为
\[
\frac{2\pi^{z_0}}{\Gamma(z_0)}|n|^{z_0-1/2}
\varphi_{\mathfrak a\mathfrak b}(n;z_0).
\tag{Sp.5}
\]
常数项与非零项分别由 \( (x^2+y^2)^{-z_0}\) 的 Fourier 积分在 \(n=0\) 与 \(n\ne0\) 求出。具体地，代入 \(\Gamma(z_0)^{-1}\int_0^\infty t^{z_0-1}e^{-t(x^2+y^2)}dt\)，先做 \(x\) 的高斯积分，剩下的 \(t\) 积分分别是 Gamma 积分与 \(K\)-Bessel 积分。然后作亚纯延拓至 \(z_0=1/2+i\tau\)。 [Pascadi，预印本 v3，§3.2–3.3，式 (3.7)、(3.13)、(3.16)](https://arxiv.org/html/2404.04239v3#S3.SS2)

精确采用 Blomer–Harcos–Michel 的同尖点迹公式 (2.10)–(2.12)，以避免两种符号下独立重新指定复共轭。将该文的 \(\rho^{\mathrm{BHM}}\) 改写为以下系数：
\[
\begin{split}
 R_F(n)&=\sqrt{|n|}\rho_F^{\mathrm{BHM}}(n)
 &&\text{（Maass）},\\
 R_F(n)&=\left(\frac{(\kappa-1)!}{(4\pi)^{\kappa-1}}\right)^{1/2}
 n^{-(\kappa-1)/2}\psi_F(n)
 &&\text{（全纯，权 }\kappa,\ n>0\text{）},\\
 R_\mathfrak a(n,\tau)&=\frac{\sqrt{|n|}}{\sqrt{\cosh(\pi\tau)}}
 \rho_\mathfrak a^{\mathrm{BHM}}(n,\tau)
 &&\text{（Eisenstein）}.
\end{split}
\tag{Sp.6}
\]
这里 \(\psi_F(n)\) 是 \(F(z)=\sum_{n>0}\psi_F(n)e(nz)\) 的经典系数。BHM 使用 \(\psi_F(n)=n^{\kappa/2}\rho_F^{\mathrm{BHM}}(n)\)。在权零处
\(W_{0,i\tau}(4\pi|n|y)=2\sqrt{|n|y}K_{i\tau}(2\pi|n|y)\)，故 Maass 的 \(R_F(n)\) 是 Pascadi 式 (3.15) 系数的一半。由 (Sp.5)，Eisenstein 的 \(R_\mathfrak a(n,\tau)\) 等于
\[
\frac{\pi^{1/2+i\tau}}{\Gamma(1/2+i\tau)\sqrt{\cosh(\pi\tau)}}\,
 |n|^{i\tau}\varphi_{\mathfrak a\infty}(n;1/2+i\tau).
\]
前因子模长为 \(1\)，因为 \(|\Gamma(1/2+i\tau)|^2=\pi/\cosh(\pi\tau)\)。所以 BHM 归一化与 Pascadi 引理 G、H 的二次型只差固定常数或共同单位相位。全纯系数已经吸收了引理 G、H 中的阶乘权。 [BHM，§2.1.3–2.1.4](https://www.numdam.org/article/ASENS_2007_4_40_5_697_0.pdf#page=8) · [Pascadi，式 (3.14)–(3.16) 和引理 G、H](https://arxiv.org/html/2404.04239v3#S3.SS4)

令 \(\dot\phi,\widetilde\phi,\check\phi\) 为 BHM (2.10) 的三种 Bessel 变换，\(B_+=\widetilde\phi,\ B_-=\check\phi\)。本处中心特征平凡，Maass 权为零，故
\[
\begin{aligned}
\dot\phi(\kappa)&=i^\kappa\int_0^\infty J_{\kappa-1}(y)\phi(y)\frac{dy}{y},\\
\widetilde\phi(\tau)&=\frac{i}{2\sinh(\pi\tau)}
\int_0^\infty (J_{2i\tau}(y)-J_{-2i\tau}(y))\phi(y)\frac{dy}{y},\\
\check\phi(\tau)&=\frac2\pi\cosh(\pi\tau)
\int_0^\infty K_{2i\tau}(y)\phi(y)\frac{dy}{y}.
\end{aligned}
\]
在 \(\tau=0\) 用连续延拓。对 \(m,n>0\)，BHM 的正负号公式用 (Sp.6) 写为
\[
\begin{split}
&\sum_{q\mid c}\frac{S(m,\varsigma n;c)}c
 \phi\!\left(\frac{4\pi\sqrt{mn}}c\right)\\
&= \frac{\mathbf1_{\varsigma=+1}}{\pi}
 \sum_{\kappa\in2\mathbb Z_{>0}} \dot\phi(\kappa)
 \sum_{F\in\mathcal B_\kappa(q)}\overline{R_F(m)}R_F(n)\\
&\quad+4\pi\sum_{F\in\mathcal B_{\rm Maass}(q)}
 \frac{ B_\varsigma(\tau_F)}{\cosh(\pi\tau_F)}
 \overline{R_F(m)}R_F(\varsigma n)\\
&\quad+\int_{\mathbb R}B_\varsigma(\tau)
 \sum_{\mathfrak a}\overline{R_\mathfrak a(m,\tau)}
 R_\mathfrak a(\varsigma n,\tau)\,d\tau .
\end{split}
\tag{Sp.7}
\]
BHM 的两式是从几何和到谱侧的反演式，写法中没有额外的 Kronecker 项。使用另一个带显式对角项的迹公式时，该项只出现在 \(m=n\)。本应用 \(m=P|\Delta'|\gg K N^\eta\)，也使它消失。常函数的两个非零 Fourier 系数都是零。Maass 谱项按 \(\tau_F\) 实数或纯虚数拆为常规与例外谱。负号形式没有全纯项。Maass 形式可取反射特征基，故 \(R_F(-n)=\epsilon_F R_F(n)\)，其中 \(|\epsilon_F|=1\)。于是负号不改变下面的两种谱二次型。 [BHM，式 (2.10)–(2.12)](https://www.numdam.org/article/ASENS_2007_4_40_5_697_0.pdf#page=8) · [Blomer–Khan，§3，式 (3.19) 的反演式](https://arxiv.org/html/1706.01245#S3)

在 (Sp.2) 中，\(z=\zeta/Y=\sqrt{uv}/w\) 的支撑落在固定区间 \([c_1,c_2]\subset(0,\infty)\)，故 \(\phi=\phi_{\xi,\xi'}\) 支撑于 \([c_1Y,c_2Y]\)，由 (Sp.3) 控制其缩放导数。这正是 BHM 引理 1(a) 的固定比例支撑 \(y\asymp Y\)。令 \(T_*=|\tau|\) 用于常规 Maass 与 Eisenstein，令 \(T_*=\kappa\) 用于偶权全纯谱。按 BHM 的归一化（Maass 权零），三种变换一致满足
\[
 |\mathcal B_\phi|\ll_{A,c_1,c_2} M_{\phi,A}\frac{1+|\log Y|}{1+Y}
       \left(\frac{1+Y}{1+T_*}\right)^A,\qquad
 M_{\phi,A}=\max_{0\le \ell\le 1+2\lceil A/2\rceil}
                Y^\ell\|\phi^{(\ell)}\|_\infty,\qquad A\ge0 .
\tag{Sp.8}
\]
这里 \(A=0\) 给出所有常规参数的界，\(A=4\) 用于高频。全纯 \(\kappa=2\) 对应 \(J_1\)，实参数 \(|\tau|\le 1\) 直接用 \(A=0\)，其中 \(\tau=0\) 按 (Sp.7) 前的连续延拓取值。 [Blomer–Harcos–Michel，Ann. Sci. ÉNS 40 (2007)，引理 1(a)，第 706–707 页](https://www.numdam.org/article/ASENS_2007_4_40_5_697_0.pdf#page=10)

为明确有限导数数目，先对 \(\Re w\ge0\) 用平凡界及一次分部积分得
\[
 \left|\int_0^\infty \phi(y)e^{-wy}\frac{dy}{y}\right|
 \ll M_{\phi,0}\min\{1,(Y|w|)^{-1}\}.
\]
在 \(w=0\) 处取平凡界。全纯核用整数阶 \(J_{\kappa-1}\) 的积分表示，此时 \(w=\pm i\sin v\)，\(v\in[-\pi,\pi]\)。正号 Maass 核等于 \((K_{2i\tau}(iy)+K_{2i\tau}(-iy))/\pi\)，从右半平面取边界值，此时 \(w=\pm i\cosh v\)。负号核由 \(K_{2i\tau}(y)\) 的积分线平移至 \(v+i\pi/2\) 得出（由偶性取 \(\tau\ge0\)），此时 \(w=i\sinh v\)，且 \(\cosh(\pi\tau)e^{-\pi\tau}\le1\)。先对 \(y\) 积分，上界在 \(v\) 上可积并允许取上述边界极限。分别按 \(Y|w|\le1\) 与 \(Y|w|>1\) 积分，三支均得 \(O(M_{\phi,0}(1+|\log Y|)/(1+Y))\)。正号的边界值表达也在 \(\tau=0\) 连续。 [DLMF，式 10.9.2、10.27.4、10.27.6、10.32.9](https://dlmf.nist.gov/10.9.E2) · [连接公式](https://dlmf.nist.gov/10.27) · [\(K\) 积分](https://dlmf.nist.gov/10.32.E9)

设 \(\mathscr D=y\partial_y\)。Bessel 方程给出 \(\mathscr D^2+y^2\) 在全纯核上特征值 \((\kappa-1)^2\)，在正号 Maass 核上特征值 \(-4\tau^2\)，而 \(\mathscr D^2-y^2\) 在负号核上特征值 \(-4\tau^2\)。对 \(T_*>1\)，利用 \(\kappa-1\ge\kappa/2\)，在 \(dy/y\) 下分部积分，将相应二阶算子的 \(m=\lceil A/2\rceil\) 次幂从核转移到 \(\phi\) 上。变换取得 \(O_m(T_*^{-2m})\) 因子，转移后权的一阶缩放半范数至多为 \(O_m((1+Y)^{2m}M_{\phi,A})\)。与零阶界取较小者即得 (Sp.8)。当 \(T_*\le1\) 时，零阶界已足够。取 \(M_\phi=M_{\phi,4}\)，只需 \(\ell\le5\) 阶缩放导数，(Sp.3) 取 \(B=3\) 时对应 \(W\) 的总阶数至多 \(15\)。例外变换满足
\[
|B_\varsigma(i r)|\ll M_\phi(1+|\log Y|)(1+Y^{-2r})
\ll M_\phi(1+|\log Y|)(1+C^2/(PVL))^\nu,\quad 0<r\le\nu.
\tag{Sp.9}
\]
为保证 \(r\to0\) 也一致，可保留式 (Sp.9) 的对数。对于 \(y\le1\)，用
\(K_{2r}(y)=\int_0^\infty e^{-y\cosh u}\cosh(2ru)\,du\)，在 \(u=\log(2/y)\) 分割，前段有界于 \(O((1+|\log y|)y^{-2r})\)，后段换元 \(u=\log(2/y)+w\)，由 \(\int_0^\infty\exp(2\nu w-e^w)\,dw<\infty\) 得同界。正号变换的分母为 \(|\sin(\pi r)|\asymp r\)。对 \(J_{2r}(y)-J_{-2r}(y)\) 使用阶数变量中值估计。逐项微分 \(J_\alpha(y)=\sum_{j\ge0}(-1)^j(y/2)^{2j+\alpha}/(j!\Gamma(j+1+\alpha))\)，在 \(|\alpha|\le 2r\le 2\nu<1\) 上有 \(|\partial_\alpha J_\alpha(y)|\ll y^{-2r}(1+|\log y|)\)。其中 \(j=0\) 的 Gamma 函数及其导数在正紧区间上一致有界，\(j\ge1\) 的阶乘分母使含 \(1+\log(j+1)\) 的和一致收敛。对于 \(y\ge1\)，上面的 \(K\) 积分一致有界，对 \(J_\alpha\) 使用 Schläfli 表示
\[
J_\alpha(y)=\frac1\pi\int_0^\pi\cos(\alpha u-y\sin u)\,du
-\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty e^{-\alpha u-y\sinh u}\,du .
\]
两项对 \(\alpha\) 的一阶导数均一致有界，第二项由 \(\int_0^\infty(1+u)e^{2\nu u-\sinh u}\,du<\infty\) 保证。对 \(y\asymp Y\) 积分即得第一界。第二界用 Kim–Sarnak 的例外参数上界。 [Kim–Sarnak，附录 2](https://www.ams.org/journals/jams/2003-16-01/S0894-0347-02-00410-1/)

取固定 \(C_0\ge 2(1+c_2)\) 和 \(T_0=C_0(1+Y)\)。在 \(T_*\le T_0\) 的整块用 (Sp.8) 的 \(A=0\) 界，此块覆盖转折区。对 \(T_*>T_0\) 按 \(T<T_*\le2T\)、\(T=2^jT_0\) 分层，用 \(A=4\)。提出 §4.2–§4.4 的密度与系数因子后，两个大筛平方根的乘积在截止 \(Q_*\) 处至多增加 \(Q_*^{2+\varepsilon'}\)，其中 \(0<\varepsilon'<1/2\) 取足够小，吸收引理 G 的谱参数小幂。低频块取 \(Q_*=T_0\)，后续各层取 \(Q_*=2T\)。常规谱合计的尺度代价至多为
\[
 \frac{M_\phi(1+|\log Y|)}{1+Y}
 \left(T_0^{2+\varepsilon'}+(1+Y)^4
       \sum_{j\ge0}(2^jT_0)^{-2+\varepsilon'}\right)
 \ll M_\phi(1+|\log Y|)(1+Y)^{1+\varepsilon'} .
\]
由于 \(Y,Y^{-1}\le N^{O(1)}\)，对数可由 \(N^\varepsilon\) 支付，剩余的尺度幂按 §5.1 的范围吸收。(Sp.3) 取 \(B=3\) 给出 \(\xi,\xi'\) 的绝对可积衰减。

### Maass 本原谱：Hecke 提取、合并和密度

先固定本原级别 \(q_0\mid q\) 以及 Maass 本原形式 \(F\)。对标准归一化的 Hecke 算子及任意 \(m,n>0\)，有
\[
\lambda_F(m)R_F(n)=\sum_{r\mid(m,n)}
\chi_{0,q_0}(r)R_F(mn/r^2),\qquad
R_F(n)=R_F(1)\lambda_F(n).
\tag{Sp.10}
\]
式中 \(\chi_{0,q_0}\) 是模 \(q_0\) 的主特征，在与 \(q_0\) 不互素的整数上为零。第一式也适用于一般 Hecke 特征基，只需 \((m,q_0)=1\)。对本原形式可有任意 \(m,n\)。全纯系数在吸收阶乘权后满足完全相同的式子。作为一个核查，\(q_0=p\) 的本原形式有 \(\lambda_F(p)^2=\lambda_F(p^2)\)，因此 Hecke 合并时若把 \(\chi_{0,q_0}(r)\) 误删，公式在分歧素数就会错。 [BHM，式 (2.2)、(2.7)、(2.8)](https://www.numdam.org/article/ASENS_2007_4_40_5_697_0.pdf#page=7)

因为 \((P,q_0)=1\)，可从 (Sp.10) 反演得
\[
R_F(Pn)=\sum_{r\mid(P,n)}\mu(r)\lambda_F(P/r)R_F(n/r).
\tag{Sp.11}
\]
核查方法是对右端的每项套 (Sp.10)。其内层 \(d\mid(P/r,n/r)\) 上 \(\chi_{0,q_0}(d)=1\)。按 \(h=rd\) 收集后，\(R_F(Pn/h^2)\) 的系数为 \(\sum_{r\mid h}\mu(r)\)，只剩 \(h=1\)。所以无需假定 \((P,n)=1\)。

固定 \(r\mid P\)，令 \(A_l=a_{rl}\)，保留 (Sp.2) 的 Fourier 相位于 \(A_l,b_k\) 中。在对单个 \(F\) 取绝对值后，可把共轭一侧的系数相应共轭。平凡中心特征使 \(\lambda_F(l)\) 实值。对两侧使用 (Sp.10) 时，两份 \(R_F(1)\) 正好给出 \(|R_F(1)|^2\)。对 \(\lambda_F(l)\lambda_F(k)\) 再使用同一 Hecke 乘法，得到一个系数为
\[
d_h=\sum_{\substack{e\ge1\\(e,q_0)=1}}
 \sum_{l'k'=h}A_{el'}b_{ek'}
\tag{Sp.12}
\]
的合并多项式。其支撑包含于 \(1\le h\ll VL/r\)。对固定 \(e\)，\(h=l'k'\) 的表示数 \(\le\tau(h)\)，由逐个 \(h\) 的 Cauchy 得
\[
\left(\sum_h\left|\sum_{l'k'=h}A_{el'}b_{ek'}\right|^2\right)^{1/2}
\ll N^\varepsilon\|A_{e\cdot}\|_2\|b_{e\cdot}\|_2.
\]
再对 \(e\) 用三角不等式和 Cauchy，
\[
\sum_e\|A_{e\cdot}\|_2\|b_{e\cdot}\|_2
\le
\left(\sum_l\tau(l)|A_l|^2\right)^{1/2}
\left(\sum_k\tau(k)|b_k|^2\right)^{1/2}
\ll_\varepsilon N^\varepsilon\|a\|_2\sqrt L.
\tag{Sp.13}
\]
这是普通整数的约数计数，不要求 \((l,k)=1\)。由乘法公式产生的 \(e\) 不能用粗略的项数估计，(Sp.13) 正是用除数数目替代项数。

对 \(\tau_F\) 的常规 dyadic 层记 \(Q_*\ge1\) 为其绝对值上界，定义 \(w_F=|R_F(1)|^2/\cosh(\pi\tau_F)\)。合并后的谱和用 Cauchy 分成
\[
\begin{split}
\left(\sum_F w_F |\lambda_F(P/r)|^2\right)^{1/2}
\left(\sum_F w_F\left|\sum_h d_h\lambda_F(h)\right|^2\right)^{1/2}.
\end{split}
\tag{Sp.14}
\]
第一因子平方由 Pascadi 引理 G 的定指标界控制。由 (Sp.10) 它就是指标 \(P/r\) 的 Fourier 二次型，且 \((P/r,q_0)=1\)，从而至多
\[
N^\varepsilon Q_*^\varepsilon(Q_*^2+\sqrt P/q_0).
\]
第二因子平方由引理 H 控制，因为 \(R_F(1)\lambda_F(h)=R_F(h)\)。分拆 \(h\) 到从 \(1\) 到 \(O(VL/r)\) 的 dyadic 区间，三角不等式及 Cauchy 至多付 \(O((\log(2N))^{1/2})\)，给出
\[
N^\varepsilon(Q_*^2+VL/q_0)\|d\|_2^2 .
\]
将本原谱求和嵌入同级别的全谱平方和只会增大右端。对例外谱，第一因子用引理 G 的 (3.28) 取权参数 \(1\)，第二因子用引理 H，后者明确也包含例外谱。此时 \(Q_*=1\) 且 \(\cosh(\pi\tau_F)^{-1}\) 夹于绝对常数之间，另乘 (Sp.9) 的 Bessel 因子即可。对常规谱，把 \(Q_*^2\) 分别提到两个括号之外，再与 (Sp.8) 求和。所有 \(r\mid P\) 合起来只付 \(\tau(P)\)。 [Pascadi，引理 G、H，期刊版引理 3.8、3.9](https://arxiv.org/html/2404.04239v3#S3.SS4)

### Maass 旧谱及全纯谱

在级别 \(q\) 的一个 \(q_0\)-本原形式的旧空间中，令
\[
 I(q)=[\Gamma_0(1):\Gamma_0(q)]
 =q\prod_{p\mid q}(1+1/p).
\]
级别 \(q_0\) 的 \(L^2\) 单位形式直接提升到级别 \(q\) 后，范数平方乘 \(I(q)/I(q_0)\)。因此先乘 \((I(q_0)/I(q))^{1/2}\)，再在旧空间选正交归一基。Kıral–Young §3 的基向量是在这个归一化后，用 \(u\mid q/q_0\) 伸缩量形成的线性组合，系数 \(\ll_\varepsilon q^\varepsilon\)。伸缩的 Fourier 公式为 \(R_{F|u}(n)=\sqrt u R_F(n/u)\)，若 \(u\nmid n\) 则为零。Maass 情形由 \(F(uz)\) 的 \((uy)^{1/2}\) 得到这个 \(\sqrt u\)。全纯情形用 \(u^{\kappa/2}F(uz)\)，再用 (Sp.6) 的 \(n^{-(\kappa-1)/2}\)，因子又是 \(\sqrt u\)。旧空间基和伸缩量的数目均为约数幂次。 [Kıral–Young，式 (3.29)–(3.30) 及 p. 248](https://ems.press/content/serial-article-files/32518#page=12) · [Blomer–Milićević，§6，基的构造](https://arxiv.org/abs/1404.7845)

在谱双线性型中，设两侧伸缩量为 \(u,v\mid q/q_0\)。二侧合计前因子至多 \(N^\varepsilon(q_0/q)\sqrt{uv}\)，因为 \(I(q_0)/I(q)\le q_0/q\)。由 \((P,q)=1\)，条件 \(u\mid Pn\) 等价 \(u\mid n\)。重标号后对 \(\lambda_F(P/r)\) 用 (Sp.11)，合并多项式跨度至多 \(VL/(uvr)\)。第一系数范数 \(\le\|a\|_2\)，第二系数范数 \(\ll\sqrt{L/v}\)，因为 \(v\mid k\) 的样本数 \(\ll L/v\)，若 \(v\) 大于 \(k\) 支撑上端则为空。式 (Sp.13) 应用于这些子序列，仍只付约数损失。旧谱中的正交化系数依赖 \(F\)，但已经对每个 \(F\) 取绝对值并使用了其一致的 \(q^\varepsilon\) 上界，故不会进入合并序列。

于是消去 \(v\) 后，相对 \(\|a\|_2^2 L\) 的平方乘数至多
\[
\frac{q_0^2u}{q^2}
\left(1+\frac{\sqrt P}{q_0}\right)
\left(1+\frac{VL}{uvq_0}\right).
\]
四项分别是
\[
\frac{q_0^2u}{q^2}\le1,\qquad
\frac{q_0u\sqrt P}{q^2}\le\frac{\sqrt P}{q},\qquad
\frac{q_0VL}{vq^2}\le\frac{VL}{q},\qquad
\frac{\sqrt P\,VL}{vq^2}\le\frac{\sqrt P\,VL}{q^2}.
\tag{Sp.15}
\]
因此该乘数至多 \((1+\sqrt P/q)(1+VL/q)\)，包括 \(q_0=q\) 的本原项。同样的比较也适用于大筛中先提出 \(Q_*^2\) 之后的常规谱以及 \(Q_*=1\) 的例外谱。例外 Bessel 参数由几何原指标的大小决定，和旧空间的伸缩量无关。

正号的全纯谱使用 (Sp.7) 第一项。令 \(w_F^{\rm hol}=|R_F(1)|^2\)，无 Maass 的 \(\cosh\) 分母。按权 \(\kappa\le Q_*\) 截断以后，在本原级别 \(q_0\) 上对 \(\lambda_F(P/r)\) 和 \(\sum_h d_h\lambda_F(h)\) 作 Cauchy。两个平方和分别为
\[
\sum_{\kappa\le Q_*}\sum_F |R_F(P/r)|^2
 \ll N^\varepsilon Q_*^\varepsilon(Q_*^2+\sqrt P/q_0),\qquad
\sum_{\kappa\le Q_*}\sum_F\left|\sum_h d_h R_F(h)\right|^2
 \ll N^\varepsilon (Q_*^2+VL/(uvq_0))\|d\|_2^2 .
\]
这里分别用了引理 G、H 的第一支，第一支的权 \((\kappa-1)!/(4\pi)^{\kappa-1}\) 已在 (Sp.6) 的两个归一化 Fourier 系数中。第二式用旧伸缩时的 \(u,v\)，本原项取 \(u=v=1\)。截断在任意部分谱上只会减小非负平方和。式 (Sp.13) 在旧伸缩后给 \(\|d\|_2\ll N^\varepsilon\|a\|_2\sqrt{L/v}\)。连同归一化伸缩 \((q_0/q)\sqrt{uv}\)，开平方后的级别损失由 (Sp.15) 控制。最后用 (Sp.8) 的 \(J_{\kappa-1}\)-Bessel 界对偶权分层求和。全纯谱没有 (Sp.9) 的例外乘数。

### 连续谱

对 (Sp.7) 的连续项，可用 Plancherel 等距的 Hecke 基代替尖点基。BHM §2.1.1 的基由模 \(q\) 的 \((\chi_1,\chi_2)\)、\(\chi_1\chi_2=\chi_{0,q}\) 及相应诱导表示的一个正交基索引，仍用相同的 \(d\tau/(4\pi)\) Plancherel 测度。其平凡中心特征特化也可标为 \((\chi,M)\)，其中 \(\chi\) 本原且 \(c_\chi^2\mid M\mid q\)。在同一 \(\tau^2\) 的连续纤维上，级别 \(q\) 的 Eisenstein 系数空间变基后，迹公式中的 Hermitian 配对及大筛中的各范数平方不变。用 \(\tau\) 或 \(-\tau\) 标记纤维时，Bessel 权及大筛的截断都关于 \(\tau\) 偶对称。在该纤维上若酉变基矩阵为 \(U\)，两个系数向量 \(X,Y\) 的配对从 \(X^*Y\) 变为 \(X^*U^*UY=X^*Y\)。这里可令 \(Y\) 来自正或负 Fourier 指标。对单个线性组合的大筛平方和亦是同一酉恒等式。 [BHM，式 (2.1) 及 (2.11)–(2.12) 后的连续谱说明](https://www.numdam.org/article/ASENS_2007_4_40_5_697_0.pdf#page=6) · [Blomer–Khan，§3.1](https://arxiv.org/html/1706.01245#S3.SS1)

当 \((h,q)=1\) 时，该基元素的 Hecke 特征值为
\[
\lambda_\tau(h)=\sum_{ab=h}\chi_1(a)\chi_2(b)(a/b)^{i\tau},
\qquad |\lambda_\tau(h)|\le\tau(h).
\]
对其带正负号的非零 Fourier 系数，(Sp.11) 仍成立，理由是 \(P\) 在全级别 \(q\) 上无分歧。由 \(\tau(P)\) 个除数和 \(|\lambda_\tau(P/r)|\ll_\varepsilon N^\varepsilon\)，可把大乘子逐点提出。剩下的两组各用引理 H 的连续谱支和 Cauchy，对应子序列长度至多 \(V/r\) 与 \(L\)，范数至多 \(\|a\|_2\) 与 \(\sqrt L\)。因此忽略 \(Q_*\) 的公共层因子后，仅付
\[
\left(1+\frac Vq\right)^{1/2}\left(1+\frac Lq\right)^{1/2}
\le \left(1+\frac{\sqrt P}q\right)^{1/2}\left(1+\frac{VL}q\right)^{1/2}.
\]
负号可在 Fourier 系数本身保留。引理 H 的负指标版本由反射 \(z\mapsto-\bar z\) 得到，反射在整个连续谱上等距并置换尖点，实谱参数不变。展开两个乘积并用 \(V+L\le 1+VL\)、\(\sqrt P\ge1\)，可逐项得到上述比较。这样连续谱满足 (Sp.1)，且没有例外 Bessel 乘数。 [BHM，§2.1.1–2.1.3](https://www.numdam.org/article/ASENS_2007_4_40_5_697_0.pdf#page=6) · [Pascadi，引理 H](https://arxiv.org/html/2404.04239v3#S3.SS4)

以上四类谱全部受 (Sp.1) 控制。将 (Sp.8)–(Sp.9) 与 (Sp.14)–(Sp.15) 结合，完成每个实谱层、例外谱和两种符号的估计，再回到 (Sp.2) 积分。因所有有限除数和、dyadic 分块与有限阶导数损失可分别以更小的 \(\varepsilon,\eta\) 吸收，得到 (Sp.1)。

## 5. 例外谱、因子公约数求和与新行

### 5.1 从单个谱块到固定因子对

应用 §4 的固定 \((V,K')\) 估计。其 Bessel 变量的平方，除去固定的 \(4\pi\) 因子，为 \(PVK'/C^2\)。由 \(q\asymp D^2/(s^2g)\)、\(C=qM\)、\(K=C/A\) 得
\[
 \frac{PV_0K}{C^2}\asymp\frac{P_*J}{AB}=\frac JH .
\tag{5.1}
\]
当 \(J\le H N^\kappa\)，且 \(K'\ll KN^\eta\)，它至多为 \(O(N^{\kappa+\eta})\)，满足 §4 的谱截断条件。任意指定的 \(\varepsilon\) 可承担随 \(\eta,\kappa\) 线性变化的固定常数倍损失。下面先写幂次主项，直到本节末再把这些损失加回。

对固定 \(V\)，函数
\[
 (K')^{1/2}\left(1+\frac{C^2}{PVK'}\right)^\nu
 \left(1+\frac{VK'}q\right)^{1/2}
\]
关于 \(K'>0\) 增加。前两因子可写成 \((K')^{1/2-\nu}(K'+C^2/(PV))^\nu\)，两个指数都正。把 \(K'\) 换成 \(KN^\eta\)，再退回 \(K\)，至多付 \(N^\eta\)，因为第一个平方根和最后一个平方根各最多增加 \(N^{\eta/2}\)，中间因子减少。包括固定比例常数后以下在 \(K\) 计算。

令 \(U_1=CA/P\asymp HT\)，并用 \(\sqrt{1+VK/q}\le1+\sqrt{VK/q}\)。对第一项，在
\[
 V_*=\frac{J^2}{R}\le V_0
\]
处 \(\min(J\sqrt R,\sqrt V R)\) 的两个分支相交。乘上 \((1+U_1/V)^\nu\) 后，左支按 \(V^{1/2-\nu}(V+U_1)^\nu\) 增加，右支减少。因此这一项至多
\[
 J\sqrt R\,(1+U_1/V_*)^\nu
 \ll J\sqrt R\,(1+H/J)^\nu(1+T/J)^\nu .
\tag{5.2}
\]
这里 \(U_1/V_*\asymp (H/J)(1+T/J)\)。若 \(V_*<1\)，以所有正实数 \(V\) 的极大值作上界仍合法。第二项使用范数上界 \(J\sqrt R\)。剩下的 \(\sqrt V(1+U_1/V)^\nu\) 随 \(V\) 增加，故在 \(O(V_0)\) 处得到
\[
 \ll J\sqrt R\,(1+H/J)^\nu\sqrt{V_0K/q},
 \qquad V_0K/q=\frac{JB}{Asg}.
\tag{5.3}
\]
这两条极大值估计覆盖 \(\Delta\) 的全部非零小块。取回 Bessel 参数及分块的 \(N^\varepsilon\) 损失，乘 Poisson 前因子 \(A/C\) 之前，一个固定 \(d\) 对的全部非零和至多
\[
 N^{\varepsilon+O(\kappa)}
 C J\sqrt{KR}
 \left(1+\frac{\sqrt P}{q}\right)^{1/2}
 (1+H/J)^\nu
 \left((1+T/J)^\nu+\sqrt{\frac{JB}{Asg}}\right).
\tag{5.4}
\]
这里 \(C/(qm)\asymp1\) 已并入光滑权。全部 \(\eta\) 损失通过先按最终 \(\varepsilon\) 选取 \(\eta\) 支付。

### 5.2 从固定因子对到平方界

利用 \(J\ll D\) 有
\[
 KR\ll \frac{BD}{A}
  \left(\frac1{s^2g}+\frac{J}{sD}\right)\ll \frac{BD}{A},
 \qquad
 \left(1+\frac{\sqrt P}{q}\right)^{1/2}
 \ll s^{3/4}\sqrt g\,\left(1+\frac{\sqrt{P_*}}{D^2}\right)^{1/2}.
\tag{5.5}
\]
第二式用 \(P=P_*/s,\ q\asymp D^2/(s^2g)\) 和 \(s,g\ge1\)。括号中两项分别用 \(T\ll D\) 和 \(sg\ge1\) 放宽。给定 \(g\)，有因子对时 \(g\ll D/s\)，其对数至多 \(O((D/s)^2/g^2)\)。于是
\[
 \sum_g (D/s)^2 g^{-2}\,s^{3/4}\sqrt g
 \ll D^2 s^{-5/4},
\tag{5.6}
\]
因为 \(\sum_{g\ge1}g^{-3/2}<\infty\)。在固定 \(s\) 的 (3.3) 中，用 (5.4) 乘上 \(A/C\)、式 (5.6) 的因子对成本和外层 \(AM\)。再除以 \((AB)^2\)，非零频率在归一化平方中至多
\[
 \begin{split}
 N^{\varepsilon+O(\kappa)}s^{-5/4}\,
 J\,\frac{D^{3/2}}{(AB)^{1/2}}\,
 \left(1+\frac{\sqrt{P_*}}{D^2}\right)^{1/2}
 (1+H/J)^\nu
 \left((1+D/J)^\nu+\sqrt{JB/A}\right).
 \end{split}
\tag{5.7}
\]
这里显式使用 \(AM\cdot A\cdot D^2/(AB)^2=D/B\)。开平方后对 \(s\mid P_*\) 作三角求和。可以只用 \(\tau(P_*)\ll_\varepsilon N^\varepsilon\)，也可直接估计
\[
 \sum_{s\mid P_*}s^{-5/8}
 \le\prod_{\ell\mid P_*}(1-\ell^{-5/8})^{-1}
 \ll_\varepsilon N^\varepsilon .
\tag{5.8}
\]
最后一步取一固定素数阈值，使其以上的每因子至多 \(\ell^\varepsilon\)，阈值以下的乘积有界。该论证对素数阶乘以及任意素数幂重数均一致。这里 \(g\) 的无穷级数绝对收敛，\(s\) 则是在所给乘数的约数集合上求和。

### 5.3 幂次账目

记 \(z_+=\max(z,0)\)。由 (5.7) 的每个因子开平方得到
\[
 \boxed{\displaystyle E(p;a_0,b_0;j,t)=
 \frac j2+\frac{3t-a_0-b_0}{4}
 +\frac{(p/2-2t)_+}{4}
 +\frac{\nu(c-j)_+}{2}
 +\max\left\{\frac{\nu(t-j)_+}{2},\frac{j+b_0-a_0}{4}\right\}.}
\tag{5.9}
\]
逐项而言，第一、二项来自 \(J D^{3/2}/(AB)^{1/2}\)，密度因子是 \((1+\sqrt{P_*}/D^2)^{1/4}\)，例外谱的尺度因子是 \((1+H/J)^{\nu/2}\)，最后的最大值来自对 (5.7) 末括号开平方。在 \(0\le j\le c\) 和 \(j\le t\) 时可去掉后两处的正部符号。保留正部可直接容许 RH 应用中的频长膨胀。

## 6. 阈值与矩形子块逐顶点比较

### 6.1 全部 Type II 顶点

固定 \(p,a_0,b_0\)。行 (5.9) 对 \(j\) 非减，对 \(t\) 非减。对 \(j\) 增量 \(u\ge0\)，基础项增加 \(u/2\)，两个可能下降的项各最多下降 \(\nu u/2\)，所以总增至少 \((1/2-\nu)u\)。向上增量至多 \(3u/4\)，因为只有末括号的第二支可能增加 \(u/4\)。对 \(t\) 增量 \(u\)，基础项增加 \(3u/4\)，密度项最多下降 \(u/2\)，其余项非减。因此 \(0\le j\le c,\ r\le t\le b_0/2\) 的最大值在 \(j=c,t=b_0/2\)。若 \(j\le c+\kappa\)，同一顶点上界增加至多 \(3\kappa/4\)，即使 \(c\in[-\kappa,0)\)。常数尺度造成的 \(O(1/\log N)\) 偏移只改变隐含常数。

对矩形应用设
\[
 a_0=x-\lambda-\delta,\qquad b_0=x-\eta-\delta,\qquad p=1-\delta,
 \qquad \lambda,\eta,\delta\ge0,\qquad c=2x-1-\lambda-\eta-\delta .
\tag{6.1}
\]
这里 \(\eta\) 是第二边的缩减量，不再表示 §5.1 的 Poisson 截断参数。顶点处 \(b_0/2-c=p-a_0-b_0/2>0\)，因为 \(p-a_0\ge\theta\)、\(b_0\le x\)、\(\theta>x/2\)。故顶点的两支是
\[
 \begin{split}
 L_1&=a_0/4+5b_0/8-p/2
       +(p/2-b_0)_+/4+\nu(p-a_0-b_0/2)/2,\\
 L_2&=a_0/4+9b_0/8-3p/4+(p/2-b_0)_+/4.
 \end{split}
\tag{6.2}
\]
在 \(\lambda=\eta=\delta=0\) 时密度正部为零，因为 \(x>1/2\)。其后最多增加 \(\eta/4+\delta/8\)，由 \(p/2-b_0=1/2-x+\eta+\delta/2\)。分别展开两支的其余仿射项，第一支相对于平衡顶点的变化至多
\[
 (-1/4+\nu/2)\lambda+(-3/8+\nu/4)\eta+(-1/4+\nu/4)\delta
 =-\frac{25}{128}\lambda-\frac{89}{256}\eta-\frac{57}{256}\delta .
\tag{6.3}
\]
第二支的变化至多 \(-\lambda/4-7\eta/8-\delta/2\)，各系数都比 (6.3) 更负。这是优化后的上包络在全部矩形子块上的单调性，包含 \(P_*=N/d_0\) 的变化。

在平衡顶点，第二支减第一支为
\[
 \frac{2x-1}{4}-\frac{\nu(1-3x/2)}2 .
\]
在 \(x=7/13\) 是 \(29/3328>0\)，对 \(x\) 的斜率为 \(1/2+3\nu/4>0\)。所需范围 \(7/13\le x<6/11\) 内第二支因此主导，且
\[
 E(1;x,x;2x-1,x/2)=\frac{11x-6}{8}=\frac{5-11\theta}{8}.
\tag{6.4}
\]
合并 (6.3) 得整个 Type II 区间在任意缩减后的统一上界
\[
 E(p;a_0,b_0;j,t)\le
 -\sigma(\theta)-\frac{25}{128}\lambda-\frac{89}{256}\eta
 -\frac{57}{256}\delta+\frac{3\kappa}{4},
 \qquad j\le c+\kappa,\quad t\le b_0/2.
\tag{6.5}
\]

### 6.2 Type I 劈分及其余行

取 \(r=(b_0-c_+)/3\)。无膨胀时 \(c\ge0\)，于是 \(r=(p-a_0)/3\)。在平衡块这正是 \(r=(x-(2x-1))/3=\theta/3\)，且 \(r\le x/3\) 因为 \(\theta\le1/2\)。在 \(j=2x-1,t=r\) 时，密度正部为 \(1/2-2r\)，末项取 \(j/4\)：其值至少 \(1/52\)，另一支至多 \(\nu/(26)\)。代入得 \(E(1;x,x;2x-1,r)=(9-22\theta)/24\)，比 \((5-11\theta)/8\) 小 \((6-11\theta)/24\)。所以 \(L<d\le L^2\) 可以并入 Type II，并保留 \((11\theta-5)/8\) 的节省。

在矩形有膨胀时，\(j\ge0\) 和 \(j\le c+\kappa\) 给 \(c\ge-\kappa\)。因此
\[
 r\le b_0/3,\qquad (p-a_0)/3-\kappa/3\le r\le(p-a_0)/3 .
\]
又有 \((p-a_0)/3-c=(4p-4a_0-3b_0)/3\ge(7\theta-3)/3\ge2/33\)，故 \(r-j\ge2/33-4\kappa/3\)。同时 \(r\ge \theta/3-\kappa/3\)。对充分小的 \(\kappa\)，这保证 \(J\ll D\)、短截断严格为正，以及 \(B/L\) 是正幂。式 (2.5) 的有效 Type II 因子区间由此闭合。

将 \(j\le c+\kappa\) 代入四条余行，得到下表。\(F_{\rm diag},F_0\) 的最坏端点均为 \(t=r\)。

| 行 | 上界 | 除膨胀外相对平衡顶点的变化 |
|---|---:|---:|
| \(I_0\) | \(b_0-p+\kappa\) | \(-\eta\) |
| \(I_1\) | \((7a_0-4p)/6+\kappa\) | \(-(7\lambda+3\delta)/6\) |
| \(F_{\rm diag}\) | \((4a_0+3b_0-4p)/6+2\kappa/3\) | \(-(4\lambda+3\eta+3\delta)/6\) |
| \(F_0\) | \((7a_0+3b_0-7p)/6+7\kappa/6\) | \(-(7\lambda+3\eta+3\delta)/6\) |

在平衡顶点，\(I_1,F_{\rm diag}\) 等于 \((3-7\theta)/6\)。它比 (6.4) 小 \((3-5\theta)/24>0\)。\(I_0=-\theta\)，\(F_0=(3-10\theta)/6\)，也都更小。先按最终 \(\varepsilon\) 选取 \(\kappa\) 和各频率尾中的幂次参数，故全部膨胀项、有限次分块和 Fourier 损失可归入 \(N^\varepsilon\)，无需重新定义 \(\sigma(\theta)\)。定理 1 取 \(\lambda=\eta=\delta=0\)、真实 \(J\le H\)，此时无需外层频长膨胀。一般子块的结论为
\[
 |S_{\rm box}|\ll AB\,N^{-\sigma(\theta)+\varepsilon}
\tag{6.6}
\]
乘以原有界外系数范数与固定光滑权常数。

### 6.3 两个有理数诊断点

旧 \(6/13\) 的临界块取 \(x=7/13,\ j=1/13,\ t=3/13,\ a_0=b_0=x,\ p=1\)。式 (5.9) 的基础项为 \(-3/52\)，密度项为 \(1/104\)，例外谱的 \(H/J\) 项为零，末项为 \(1/52\)，因为 \(7/832<1/52\)。于是
\[
 E(1;7/13,7/13;1/13,3/13)=-3/104 .
\tag{6.7}
\]
以 \(X\) 为底为 \(-3/56\)。在 \(\theta=4/9\) 处取 \(x=5/9,\ j=c=1/9,\ t=x/2=5/18\)。基础项为 \(-1/72\)，密度项和 \(H/J\) 项都为零，末项为 \(1/36\)，因为 \(\nu/12<1/36\)。所以
\[
 E(1;5/9,5/9;1/9,5/18)=1/72 .
\tag{6.8}
\]
这是平方层需再节省严格超过 \(N^{1/36}\) 的诊断点。式 (6.5) 讨论的是受 \((p,a_0,b_0)\) 共同约束的顶点上包络，足以控制真实子块。

## 7. RH 下的尖锐截断除数相关

### 7.1 外层 Poisson 与尖锐截断

展开两个除数和，对每个 \(v\le Y,w\le Z\) 置 \(d_0=(v,w)\)。若 \(d_0\nmid N\)，没有相容的两个同余。否则令 \(v=d_0v'\)、\(w=d_0w'\)、\(P=N/d_0\)。取 \(n=vu\) 则 \(u\equiv P\overline{v'}\pmod{w'}\)，从而
\[
\sum_{u\equiv P\overline{v'}\bmod w'}f_0(v'u/P)
=\frac{P}{v'w'}\sum_{h\in\mathbb Z}
\widehat f_0\!\left(\frac{Ph}{v'w'}\right)e_{w'}(Ph\overline{v'}).
\tag{G1}
\]
确切地说，在给定剩余类 \(u=r+w'z\) 上对 \(z\) 作 Poisson，变换 \(y=v'(r+w'z)/P\) 得雅可比 \(P/(v'w')\) 和相位 \(e(hr/w')\)。\(f_0\) 的支撑使延拓到所有整数 \(u\) 不增加原和。对 \(w'=1\) 约定惟一剩余类的指数为 \(1\)。

若 \(d_0\) 不平方自由，Möbius 乘积为零。若 \(d_0\) 平方自由，则
\[
\mu(d_0v')\mu(d_0w')=\mu(v')\mu(w')\,1_{(v',d_0)=1}1_{(w',d_0)=1}.
\tag{G2}
\]
互反后，一侧的 \(d_0\) 筛选可留在外层有界系数中。另一侧 \(b'=dm\) 的筛选分为 \(1_{(d,d_0)=1}1_{(m,d_0)=1}\)。在 Type II，第一因子留在 \(d\) 系数中，第二因子连同外层变量的筛选一起在非负 Cauchy 平方和中放宽。按 \(s=(d,P)\) 分组时，共同的 \(1_{(a,s)=1}\) 也这样放宽。即使 \((d_0,P)>1\)，仍然先有 (G2)，再有约化级别与 \(P/s\) 互素。在 Type I，把 \(d\) 的筛选留在短系数，对 \(m\) 的筛选用 \(\sum_{\ell\mid(m,d_0)}\mu(\ell)\) 展开。置 \(m=\ell m_1\) 后，外层 \((a,d_0)=1\) 保证 \((a,\ell)=1\)，倒数相位的额外乘子是单位。Ramanujan 公因子界保留，非零 Weil 补全使用缩短后的实际区间。总容斥成本至多 \(\tau(d_0)\ll_\varepsilon N^\varepsilon\)。

对 \(v\le X\)，取固定光滑 \(\varpi\)，于 \((0,1]\) 等于 1、于 \([2,\infty)\) 等于 0。权 \(\varpi(2^i v/X)-\varpi(2^{i+1}v/X)\) 在 \(i\ge0\) 的和望远镜等于 1。其尺度 \(X/2^i\) 不超过 \(X\)，且正整数只落在 \(O(\log(2N))\) 个可能尺度上。对 \(w\) 用同一划分。将原除数分成 \(O(\log^2(2N))\) 个光滑二进块，物理尺度记 \(A_0,B_0\)。互反并交换命名时使 \(B_0\) 表示分解一侧的尺度。约化尺度为 \(A'=A_0/d_0\)、\(B'=B_0/d_0\)，且
\[
H'=\frac{A'B'}P=\frac{A_0B_0}{Nd_0}.
\]
固定 \(\zeta>0\)。由 Schwartz 衰减和比较积分，
\[
\sum_{\substack{h\ne0\\|h|>H'N^\zeta}}
(1+|h|/H')^{-L}
\ll_L(1+H')N^{-(L-1)\zeta}.
\tag{G3}
\]
若 \(H'N^\zeta\ge1\)，将第一项和后续积分分别估计。若 \(H'N^\zeta<1\)，首项已处在衰减区，后续积分从首项起估计，界仍成立。各尺度和 Poisson 前因子均为 \(N^{O(1)}\)，取 \(L\) 充分大，使总尾部为任意负幂。用光滑截频实现该截断，等于一至 \(H'N^\zeta\)，等于零于 \(2H'N^\zeta\) 之后。对两种符号的非零 \(h\) 作二进分块。每个保留块满足 \(PJ/(A'B')\ll N^\zeta\)，固定尺度常数可吸收到 \(O(1/\log N)\) 的指数偏移。

光滑权在固定缩放座标 \(x_1,x_2,z\) 的紧支撑上含有
\[
(x_1x_2)^{-1}
\widehat f_0\!\left(\frac{PJz}{A'B'x_1x_2}\right)
e\!\left(\pm\frac{PJz}{A'B'x_1x_2}\right).
\tag{G4}
\]
末项由互反律引入。对任意固定阶数求导，只出现有界倒数坐标及 \(u^k\widehat f_0^{(\ell)}(u)\)，其中 \(u=PJz/(A'B'x_1x_2)\)。因三个坐标均远离零，这些表达式对 \(PJ/(A'B')\) 一致有界。尺度比 \(J/(H'N^\zeta)\ll1\) 也控制截频的归一化导数。两个对数因子可各除以 \(\log(2N)\) 并入光滑权，最终补回 \(O(\log^2(2N))\)。

保留 (1.3) 中的尖锐整数截止。在外变量上把它并入系数。分解侧的 Type II 使用 (2.3) 的精确整数值过渡，Type I 使用 §2.3 的区间补全和分部求和。故这部分至多付对数因子，无边界近似误差。

### 7.2 子块估计与求和

令 \(A_0=N^{x-\lambda},B_0=N^{x-\eta},d_0=N^\delta\)。将 (G1) 中的乘数 \(P=N/d_0\) 对应到 §2–6 的 \(P_*\)，将 \(A',B'\) 对应到 \(A,B\)。因 \(H'=A'B'/P\)，(G3) 后 \(j\le c+\zeta+O(1/\log N)\)，而 \(c=2x-1-\lambda-\eta-\delta\)。这正是 (6.1) 和 (6.5)。只要有保留的非零 \(h\)，就有 \(\lambda+\eta+\delta\le 2x-1+\zeta+O(1/\log N)\)。因此 \(a_0,b_0\ge\theta-O(\zeta+1/\log N)\)、\(p\ge2\theta-O(\zeta+1/\log N)\)，§6.2 的短截断在所有这些块上合法。在 §3 的每个 \(s\) 组，约化乘数为 \(P_*/s\gg P_*/D\)，且 \(K\ll BD/A\)。记 §3 的内层 Poisson 膨胀参数为 \(\eta_{\rm in}\)，则保留的非零频率满足 \(|k|\ll KN^{\eta_{\rm in}}\)。由于 \(|\Delta|\ge1\)，约化后的 \(P|\Delta|\) 与 \(|k|\) 的以 \(N\) 为底的对数差至少为 \(p+a_0-b_0-2t-\eta_{\rm in}-O(1/\log N)\ge 5\theta-2-O(\zeta+\eta_{\rm in}+1/\log N)>0\)，其中 \(\zeta,\eta_{\rm in}\) 充分小且 \(N\) 充分大。故若采用带显式 Kronecker 项的迹公式，保留块的这两个指标不相等。

由 (6.5) 及 §6.2 的四条余行，该块的非零频率和至多为 \(A'B' N^{-\sigma(\theta)+O(\zeta)+\varepsilon_1}\)，包括 \(c<0\) 但有保留频率的块。还原 (G1) 的前因子 \(P/(A'B')\)，得 \(P N^{-\sigma(\theta)+O(\zeta)+\varepsilon_1}\)。先取 \(\zeta\) 使 \(O(\zeta)\) 可由最终 \(\varepsilon\) 支付，再分配 \(\varepsilon_1\) 和有限次约数、对数损失。\(P\le N\)，且对 \(d_0\mid N\) 的求和只有 \(\tau(N)\) 项。因此所有非零频的总误差为 \(O_{f_0,\theta,\varepsilon}(N^{1-\sigma(\theta)+\varepsilon})\)。

### 7.3 零频与奇异级数

(G1) 的零频精确等于 \(N\widehat f_0(0)\mathcal C(Y,Z;N)\)，其中
\[
\mathcal C(Y,Z;N)=
\sum_{\substack{v\le Y,w\le Z\\(v,w)\mid N}}
\frac{\mu(v)\mu(w)(v,w)}{vw}\log v\log w .
\]
去掉对数后的系数 Dirichlet 级数在 \(\Re s,\Re t>0\) 绝对收敛，等于
\[
\prod_\ell \left(1-\ell^{-1-s}-\ell^{-1-t}
+1_{\ell\mid N}\ell^{-1-s-t}\right)
=\frac{G_N(s,t)}{\zeta(1+s)\zeta(1+t)} .
\]
令 \(X_\ell=\ell^{-1-s},Y_\ell=\ell^{-1-t}\)。逐素数相除，\(G_N\) 的局部因子为
\[
1+\frac{(\ell\,1_{\ell\mid N}-1)X_\ell Y_\ell}
{(1-X_\ell)(1-Y_\ell)}.
\]
写 \(G_N(s,t)=\sum_{d,e}g_N(d,e)d^{-s}e^{-t}\)。对任意 \(0<\eta<1/2\)，几何级数展开给
\[
\sum_{d,e}|g_N(d,e)|(de)^{1/2-\eta}
\le
\prod_{\ell\nmid N}(1+O_\eta(\ell^{-1-2\eta}))
\prod_{\ell\mid N}(1+O_\eta(\ell^{-2\eta}))
\ll_{\eta,\varepsilon}N^\varepsilon.
\tag{G9}
\]
第一积绝对收敛。第二积中充分大的 \(\ell\) 的局部因子不超过 \(\ell^\varepsilon\)，有限小素数只改变常数。这覆盖素数阶乘 \(N\)。

RH 下 Littlewood 的 Mertens 界 \(\sum_{n\le T}\mu(n)\ll_\eta T^{1/2+\eta/2}\) 连同分部求和，给
\[
\sum_{n\le T}\frac{\mu(n)}n=O_\eta(T^{-1/2+\eta}),\qquad
\sum_{n\le T}\frac{\mu(n)\log n}{n}=-1+O_\eta(T^{-1/2+\eta}).
\]
常数来自 \(1/\zeta(1)=0\) 及 \((1/\zeta)'(1)=1\)：这两级数借 RH 界作尾积分可从 \(\Re s>1\) 连续到 \(s=1\)。因此卷积一侧为
\[
L_Y(d)=\sum_{n\le Y/d}\frac{\mu(n)\log(dn)}n
=-1+O_\eta\big((1+\log d)(Y/d)^{-1/2+\eta}\big)
\]
对所有 \(d\) 成立。当 \(Y/d<1\)，左边为空和，误差界覆盖 \(1\)。另有有限和的绝对界 \(L_Y(d)\ll (1+\log Y)^2\)。用 \(L_Y(d)L_Z(e)-1=(L_Y(d)+1)L_Z(e)-(L_Z(e)+1)\) 与 (G9) 求和，对 \(\log d,\log e\) 用任意小幂次吸收，并在 (G9) 相应缩小 \(\eta\)。所得为
\[
\mathcal C(Y,Z;N)=G_N(0,0)
+O_\varepsilon\!\left(N^\varepsilon(Y^{-1/2}+Z^{-1/2})\right).
\]
逐项代入 \(s=t=0\) 得
\[
G_N(0,0)=\mathfrak S(N)=
\prod_{\ell\mid N}(1-\ell^{-1})^{-1}
\prod_{\ell\nmid N}(1-(\ell-1)^{-2}).
\]
若采用另一种旧稿权 \(\sum_{v\mid n,v\le Y}\mu(v)\log(Y/v)\)，卷积一侧为 \(\log(Y/d)\sum_{n\le Y/d}\mu(n)/n-\sum_{n\le Y/d}\mu(n)\log n/n\)，常数为 \(+1\)，误差仍由 (G9) 控制。非零频中的对数权也只增加对数因子。RH 输入只涉及 \(\zeta\)。 [Soundararajan，Littlewood 定理的定量陈述](https://arxiv.org/pdf/0705.0723#page=1)

当 \(Y=Z=N^{1-\theta}\) 时，\(x/2>\sigma(\theta)\)，故零频误差小于目标误差。合并得到
\[
\mathcal R_{Y,Z}(N)=N\widehat f_0(0)\mathfrak S(N)
+O_{f_0,\theta,\varepsilon}\!\left(N^{1-\sigma(\theta)+\varepsilon}\right).
\]
固定 \(0<\eta\le1/143\) 并取 \(\theta=5/11+\eta\)，即得到 \(Y=Z=N^{6/11-\eta}\)。

## 8. Lean 4.36.0 证书与核验范围

配套证书为 `SpectralFiveElevenths.lean`。证书在 Lean 4.36.0 中核验以下命题。

| 证明稿内容 | Lean 定理 |
|---|---|
| 行的单调性、频长膨胀与顶点公式 | `spectral_mono_j`、`spectral_mono_t`、`spectral_frequency_padding`、`endpoint_identity` |
| 平衡全部行、短截断及严格门槛 | `balanced_all_rows`、`balanced_cutoff`、`balanced_endpoint`、`five_elevenths_boundary`、`saving_positive` |
| 原临界值和 \(4/9\) 的缺口 | `six_thirteenths_old_block`、`four_ninths_gap` |
| 旧形式四项展开的伸缩不等式 | `oldform_inequality`，在任意线性有序域中陈述 |
| 公因子约化、共同模数、Ramanujan 公因子和因子筛选 | `unramified_lcm`、`common_completion_modulus`、`zero_frequency_gcd`、`screen_product` |
| 矩形缩减、膨胀与严格节省 | `rectangle_endpoint_shrink`、`rectangle_spectral`、`rectangle_elementary_padding`、`rectangle_strict` |

指数比较用有理数形式化。正文的同一比较由有限个仿射式、正部和取最大值构成，适用于实指数。Kuznetsov、谱大筛、Bessel 和 RH 输入由正文中的解析论证及所引定理支撑。编译时对 23 条公开定理逐条 `#print axioms`，其传递依赖限于标准公理 `propext`、`Classical.choice`、`Quot.sound`。零警告、无 `sorry`、无自定义公理。

在题给 Farey–Goldbach 项目的 `lean` 目录内，使用已构建的 Mathlib 依赖，复现命令如下。将末行的证书路径替换为实际保存位置。

```powershell
$certificateLibs = @(Get-ChildItem -Directory .\.lake\packages |
    ForEach-Object { Join-Path $_.FullName '.lake\build\lib\lean' } |
    Where-Object { Test-Path -LiteralPath $_ })
$env:LEAN_PATH = $certificateLibs -join [IO.Path]::PathSeparator
lean --version
lean -DwarningAsError=true '.\FareyGoldbach\SpectralFiveElevenths.lean'
```
