# Paper 3 无条件尖锐截断除数相关与非对称截断区域

记 $e(u)=e^{2\pi i u}$、$e_q(u)=e(u/q)$，$\widehat f(\xi)=\int_{\mathbb R}f(x)e(-x\xi)\,dx$，并令 $u_+=\max(0,u)$。所有尺度指数均以环境整数 $N\ge2$ 为底。谱论方向中 $A=N^a$ 是互反后的外变量尺度，$B=N^b$ 是分解 Möbius 权的一侧。定义
$$
 \mathcal D_{\rm spec}=\{(a,b)\in\mathbb R^2:
  a+b>1,\quad 5a+2b<4,\quad 2a+9b<6\}.
 \tag{1}
$$
尖锐截断相关的无条件渐近式适用于 $\mathcal D_{\rm spec}\cup\mathcal D_{\rm spec}^{\rm swap}$，其中上标表示交换两个坐标。乘积指数的上确界为 $46/41$，两种方向的极限点互为交换。以下给出解析输入、可行域、统一收缩裕量和零频估计。

## 矩形解析接口和五条指数行

设 $P_*=N^p$ 为正整数且 $P_*\le N$，$c=a+b-p$，$H=AB/P_*$，$J=N^j\ge1$。估计
$$
 S_{\rm box}=\sum_{\substack{u\asymp A,\,v\asymp B\\(u,v)=1\\
             (u,d_0)=(v,d_0)=1}}
 \beta_u\mu(v)\sum_{|h|\asymp J}\Phi(u/A,v/B,h/J)e_v(P_*h\bar u),
 \qquad d_0\mid N .
 \tag{2}
$$
这里 $\beta_u$ 有界，$\Phi$ 系数归一化后的各固定阶半范数有界，或按 $N^{O(\kappa)}$ 放大，外变量及分解侧可有尖锐区间截止。频率范围为 $j\le c+\kappa$，其中 $\kappa\ge0$。使用短尺度 $N^r$，要求 $0<r\le b/3$ 且 $r-j$ 有固定正裕量。短因子尺度写成 $D=N^t$，有 $r\le t\le b/2$，二进块固定比例常数造成的指数偏移为 $O(1/\log N)$。

采用已核验的 `SpectralFiveElevenths_Proof.md` §§2–5 的矩形估计。除去 $\|\beta\|_\infty AB$ 后，估计由以下五行的各 $N^{\text{行}}$ 之和控制，乘上 $N^{\varepsilon+O(\kappa+\chi)}$。Type II 两行与谱行取所有保留 $t$ 的上界。这里 $\chi>0$ 是内层 Poisson 截频膨胀，外层 $\kappa$ 与内层 $\chi$ 均可取任意小的固定正数。
$$
\begin{aligned}
 I_0&=j-a,& I_1&=j+r+a/2-b,\\
 F_{\rm diag}&=(j-t)/2,& F_0&=j-t/2-b/2,\\
 E(p;a,b;j,t)&=\frac j2+\frac{3t-a-b}{4}
  +\frac{(p/2-2t)_+}{4}
  +\frac{\nu(c-j)_+}{2}
  +\max\left\{\frac{\nu(t-j)_+}{2},\frac{j+b-a}{4}\right\},
 &\nu&=\frac7{64}.
\end{aligned}
\tag{3}
$$
以下交代其适用条件和各行的归一化。

1. 令 $u_0=\mu 1_{n\le N^r}$、$v_0=\mu-u_0$。由 $\mu*\mathbf1=\delta_1$ 得 $\mu=2u_0-u_0*u_0*\mathbf1+v_0*v_0*\mathbf1$。因 $r\le b/3$ 和 $b$ 有固定正下界，$2u_0$ 在分解盒中消失。将 $u_0*u_0*\mathbf1$ 的前两因子乘积记为 $d$。在 $d\le N^r$ 时长系数为常数。在 $N^r<d\le N^{2r}$ 时长因子 $\gg B/N^{2r}\ge N^r$（比例常数省略）。$v_0*v_0*\mathbf1=v_0*(v_0*\mathbf1)$ 的两因子也均超过 $N^r$。Type II 先选出较短因子，再按两因子二进分块，长尺度 $M\asymp B/D$。$(dm,d_0)=1$ 正好分成两条单变量筛选。

2. Type I 互反后，对长变量以 $u$ 为模作区间补全。把 $(m,d_0)=1$ 容斥为 $\ell\mid d_0,\ m=\ell w$，则 $\ell$ 为模 $u$ 的单位，长度缩为 $\asymp B/(d\ell)$。零频 Ramanujan 界为 $(u,P_*h)$，且对固定非零 $P_*h$，$\sum_{u\asymp A}(u,P_*h)\ll A\tau(|P_*h|)$，由恒等式 $(u,k)=\sum_{\ell\mid (u,k)}\varphi(\ell)$ 得到。非零补全用 Weil–Estermann 界和区间 Fourier 系数 $O(1/|k|)$。公因子损失由 $\sum_{1\le |k|\le u/2}(u,P_*h,k)^{1/2}/|k|\ll\tau(u)\log(2u)$ 控制，按 $\ell\mid u,\ell\mid k$ 分组即可。长变量分部求和后，两项总界分别为 $JB$ 与 $A^{3/2}N^rJ$，再除以 $AB$ 就是 $I_0,I_1$。这里及下文的中间总界省略 $N^\varepsilon$ 与频率膨胀损失。

3. Type II 先固定 $s=(d,P_*)$，写 $d=sd'$、$P=P_*/s$。逐素数取最小赋值即得 $(P,d')=1$。对 $u,m$ 作 Cauchy–Schwarz，平方成本为 $AM$，外层尖锐限制在平方展开前由非负光滑包络放宽。对因子对 $d'_1=g\alpha,d'_2=g\beta$，令 $(\alpha,\beta)=1,\ q=g\alpha\beta,\ \Delta=h_1\beta-h_2\alpha$。共同逆元的模为 $qm$，有 $(P,q)=1$，平方后的相位是 $e_{qm}(P\Delta\bar u)$。这些结论允许 $m,q,s,d_0$ 共享素数。若 $\Delta=0$，则 $(h_1,h_2)=k(\alpha,\beta)$，有 $O(J/T)$ 个非零整数 $k$，其中 $T=D/(sg)$。按 $g$ 求和给出 $O(JD/s\cdot\log(2N))$ 对。归一化平方界为 $J/(sD)$。若 $\Delta\ne0$，对 $u$ 模 $qm$ Poisson 的 $k=0$ 项给 Ramanujan 系数。对 $m$ 求和后
   $$
   \sum_{m\asymp M}\frac{|S(P\Delta,0;qm)|}{qm}
   \ll N^\varepsilon \frac{(q,\Delta)}q
   \le N^\varepsilon\frac{(g,\Delta)}g
       \frac{(\alpha,h_1)}\alpha\frac{(\beta,h_2)}\beta .
   $$
   对 $g$ 二进分块，先固定 $\alpha,\beta,h_1,h_2$ 并求 $g$，再求 $\alpha,\beta$。用前一条公因子平均的带 $1/n$ 版本得 $O(N^\varepsilon J^2)$。归一化平方界为 $J^2/(D^2M)$，开平方分别得到 $F_{\rm diag},F_0$。

4. **谱大筛输入。** 写 $S(m,n;q)=\sum_{y\bmod q}^{*}e_q(m\bar y+ny)$。对模数 $q\mid c_{\mathrm{mod}}\asymp C$、$(P,q)=1$、$n\asymp V,k\asymp K'$（$V,K'\ge1$）、任一符号和固定比例光滑权 $W$，采用已核验的固定因子对估计（原稿 (Sp.1)）
   $$
   \left|\sum_{n,k}a_n b_k\sum_{q\mid c_{\mathrm{mod}}}
     W(n/V,k/K',c_{\mathrm{mod}}/C) S(Pn,\pm k;c_{\mathrm{mod}})\right|
   \ll C N^{\varepsilon+O(\kappa+\chi)}\|a\|_2\sqrt{K'}
      \Big(1+\frac{\sqrt P}{q}\Big)^{1/2}
      \Big(1+\frac{VK'}q\Big)^{1/2}
      \Big(1+\frac{C^2}{PVK'}\Big)^\nu .
   \tag{4}
   $$
   此处 $|b_k|\le1$，尺度及其所需倒数为 $N^{O(1)}$，且 $PVK'/C^2\ll N^{O(\kappa+\chi)}$。该输入使用同尖点 Kuznetsov 反演、定指标界、谱大筛和 Kim–Sarnak 界。权分离把 $c_{\rm mod}$ 换成 $4\pi\sqrt{Pnk}/c_{\rm mod}$，尺度为 $Y_s=4\pi\sqrt{PVK'}/C$。常规 Bessel 层的总成本是 $O((1+|\log Y_s|)(1+Y_s)^{1+\varepsilon'})$，例外层的乘数是 $O((1+|\log Y_s|)(1+C^2/(PVK'))^\nu)$。对应本原级别 $q_0\mid q$ 的两项大筛密度为 $1+\sqrt P/q_0$ 与 $1+VK'/q_0$。大指标 $Pn$ 先通过无分歧 Hecke 反演提出 $P/r'$，$r'\mid(P,n)$，合并多项式的支撑长度至多 $VK'/r'$，其二范数由约数界与 Cauchy 控制为 $N^\varepsilon\|a\|_2\sqrt{K'}$。旧形式两侧伸缩量 $u_1,v_1\mid q/q_0$ 给出平方乘数
   $$
    \frac{q_0^2 u_1}{q^2}
    \Big(1+\frac{\sqrt P}{q_0}\Big)
    \Big(1+\frac{VK'}{u_1v_1q_0}\Big)
    \le \Big(1+\frac{\sqrt P}q\Big)\Big(1+\frac{VK'}q\Big).
   $$
   展开后，逐项用 $q_0u_1\le q,\ q_0\le q,\ v_1\ge1$。连续谱的单位化 Hecke 特征值有约数界，密度乘数由 $(1+V/q)(1+K'/q)\le(1+\sqrt P/q)(1+VK'/q)$ 控制，其中 $V+K'\le1+VK'$。这些输入的参数均允许非对称 $A,B$。原稿 §4 的同尖点反演没有额外 Kronecker 项，下文也验证采用显式对角版本时指标不同。 [Blomer–Harcos–Michel，式 (2.10)–(2.12) 与引理 1](https://www.numdam.org/article/ASENS_2007_4_40_5_697_0.pdf#page=8) · [Pascadi，引理 G、H](https://arxiv.org/html/2404.04239v3#S3.SS4) · [Kim–Sarnak，附录 2](https://www.ams.org/journals/jams/2003-16-01/S0894-0347-02-00410-1/)

5. 对当前因子对，$q\asymp D^2/(s^2g)$，$C=qM$，$K=C/A$，$V_0=JT$，$R=1+J/T$。每个 $\Delta$ 的原像是沿 $(\alpha,\beta)$ 的格点列，最多 $O(R)$ 对，总对数 $O(J^2)$。因此 $V$ 块系数满足 $\|a_V\|_2\ll\min(J\sqrt R,\sqrt V R)$。Poisson 因子是 $A/(qm)$；用 Schwartz 衰减舍掉 $|k|\gg KN^\chi$，误差可小于任意指定负幂。非空频块有 $1\le K'\ll KN^\chi$，且
   $$
     \frac{PVK'}{C^2}\ll N^\chi\frac{PV_0 K}{C^2}
     \asymp N^\chi\frac{P_*J}{AB}\ll N^{\kappa+\chi}.
   $$
   在 (4) 中，含 $K'$ 的三因子乘积随 $K'$ 递增，因为 $\nu<1/2$。以 $KN^\chi$ 代入后退至 $K$ 只付 $N^{O(\chi)}$。把 $1+\sqrt{VK/q}$ 的两项分别估计。第一项中 $\min(J\sqrt R,\sqrt V R)(1+CA/(PV))^\nu$ 的上界在两范数支相交的 $V=J^2/R$ 取得，给 $J\sqrt R(1+H/J)^\nu(1+T/J)^\nu$。第二项用 $J\sqrt R$，而 $\sqrt V(1+CA/(PV))^\nu$ 随 $V$ 增加，取 $V\ll V_0$，给 $J\sqrt R(1+H/J)^\nu \sqrt{V_0K/q}$，且 $V_0K/q\asymp JB/(Asg)$。因 $J\ll D$，有 $KR\ll BD/A$，并有
   $$
   (1+\sqrt P/q)^{1/2}\ll s^{3/4}\sqrt g\,(1+\sqrt{P_*}/D^2)^{1/2}.
   $$
   对因子对求和用 $\sum_g (D/s)^2 g^{-2}s^{3/4}\sqrt g\ll D^2s^{-5/4}$。乘回 $A/C$ 与 Cauchy 成本 $AM$，除以 $(AB)^2$，保留的非零块的归一化平方总界为
   $$
    N^{\varepsilon+O(\kappa+\chi)}s^{-5/4}
    \frac{JD^{3/2}}{\sqrt{AB}}
    (1+\sqrt{P_*}/D^2)^{1/2}(1+H/J)^\nu
    \big[(1+D/J)^\nu+\sqrt{JB/A}\big].
   $$
   这里使用 $AM\cdot A\cdot D^2/(AB)^2=D/B$。开平方再对 $s\mid P_*$ 求和只付约数损失，所得就是 $E$。

对 (2) 的分离，在三个对数坐标上 Fourier 反演，有限阶半范数控制变换的 $L^1$ 范数。对分解侧整数截止 $v\le L$，在 $\log(v/B)$ 上以 $\log((\lfloor L\rfloor+1/2)/B)$ 为中心，取宽 $O(1/B)$ 的光滑阶跃，窄到过渡区不含整数采样点。乘固定紧支撑乘子后，一阶导的 $L^1$ 范数为 $O(1)$，二阶为 $O(B)$，所以变换由 $\min(1,|\xi|^{-1},B|\xi|^{-2})$ 控制，$L^1$ 损失为 $O(\log(2B))$。阶跃和原光滑权分别分离。把 $v=dm$ 代入时，对数 Fourier 扭转恰为两项单变量因子的乘积，模长为 $1$。Type I 则直接保留整数区间。于是上述矩形输入适用于尖锐截止。



## 截断最优化与精确可行域

令 $R_B=b/3,\ R_A=(p-2a+b)/3,\ r=\min(R_B,R_A)$。在 $j=c,t=R$ 时，
$$
 I_1(c,R)-F_{\rm diag}(c,R)=\frac{3R-(p-2a+b)}2.
$$
第一行随 $R$ 增加，第二行随 $R$ 减少。在 $R\le b/3$ 上，两者最大值的最小点是将交点 $R_A$ 截到 $b/3$，即 $r$。在 $c<r\le b/3$ 时 $c<b$，所以 $F_0(c,r)=F_{\rm diag}(c,r)+(c-b)/2$ 更小。$I_0$ 与谱行的最坏顶点无须使用 $r$ 选取。具体地，$a\le p/2$ 时 $r=R_B$，$a\ge p/2$ 时 $r=R_A$。取 $a=b=x,\ p=1,\ x\ge1/2$ 得 $r=(1-x)/3$。

固定 $p,a,b$ 后，$E$ 随 $j,t$ 非减。$j$ 增加 $u\ge0$ 时，基础项增加 $u/2$，两个可能下降的项各至多下降 $\nu u/2$，故总增量至少为 $(1/2-\nu)u$。上界为 $3u/4$，因为除基础项外只有最大值的第二支能增加，至多增加 $u/4$。$t$ 增加 $u$ 时，基础项增加 $3u/4$，密度项至多下降 $u/2$，其余项非减。若 $c\le b/2$，则在 $j=c,t=b/2$ 有
$$
\begin{aligned}
 L_1(p;a,b)&=a/4+5b/8-p/2+(p/2-b)_+/4+(\nu/2)(p-a-b/2),\\
 L_2(p;a,b)&=a/4+9b/8-3p/4+(p/2-b)_+/4,\qquad
 E(p;a,b;c,b/2)=\max(L_1,L_2).
\end{aligned}
\tag{5}
$$
对于 $0\le j\le c+\kappa,\ t\le b/2$，单调性和 $j$ 增量上界给 $E\le\max(L_1,L_2)+3\kappa/4$。比较中的 $c$ 可以为负，式 (3) 的正部定义在全实轴上。

在 $p=1,\ a+b>1$ 时，要求 $0<r\le b/3,\ r\ge c$，以及五条行在 $0\le j\le c,\ r\le t\le b/2$ 全部严格负。则 $F_{\rm diag}$ 在 $j=c,t=r$ 强制 $r>c$。因 $r\le R_A$，这给 $5a+2b<4$。可在 $j=c,t=b/2$ 使用 (5)，其 $L_2<0$ 和密度项非负给 $2a+9b<6$。即使允许任取短截断 $R$，在 $j=c,t=R$ 时，$F_{\rm diag}<0$ 与 $I_1<0$ 也分别要求 $R>c$ 与 $R<1-3a/2$，仍强制 $5a+2b<4$。谱顶点与 $R$ 无关，因此更换短截断无法放宽这两条边。

反过来，(1) 给 $3/7<a<2/3,\ 1/3<b<4/7$，分别把 $b>1-a$ 或 $a>1-b$ 代入两条上半平面即可。$R_A-c=(4-5a-2b)/3>0$。若 $a\ge1/2$，直接有 $3a+2b<3$，故 $R_B-c>0$。若 $a\le1/2$，则 $a+2b/3<1/2+8/21<1$，同样 $R_B-c>0$。于是 $0<c<r\le b/3$。在 $j=c,t=r$ 有
$$
 I_0=b-1<0,\quad
 I_1\le -(r-c)/2=F_{\rm diag},\quad
 F_0=F_{\rm diag}+(a-1)/2 .
 \tag{6}
$$
中间不等式等价于 $3r\le 1-2a+b$。这些行随 $j$ 增加，后两行随 $t$ 减少，故 (6) 控制整个区间。

谱行在两段的精确公式为
$$
\begin{array}{c|cc}
 & L_1(1;a,b)& L_2(1;a,b)\\ \hline
 b\ge1/2 &(50a+153b-114)/256 &(2a+9b-6)/8\\
 b\le1/2 &(50a+89b-82)/256 &(2a+7b-5)/8 .
\end{array}
\tag{7}
$$
在 $b\ge1/2$ 的闭域，用
$50a+153b=\frac{144}{41}(5a+2b)+\frac{665}{41}(2a+9b)$，得 $L_1\le-27/2624$。在 $b\le1/2$ 的闭域，
$50a+89b=10(5a+2b)+69b\le40+69/2$，故 $L_1\le-15/512$。同样
$2a+7b\le(8+31b)/5\le47/10$ 及
$2a+9b\le(8+41b)/5\le57/10$，故 $L_2\le-3/80$ 且第二条上半平面自动成立。低密度段两谱支的零线分别为 $50a+89b=82,\ 2a+7b=5$，均在该可行闭域之外。该段的可行边正是 $5a+2b=4$ 和 $a+b=1$，相交于 $(2/3,1/3)$。

两支的点态次序由下式精确判定
$$
 L_2-L_1=(14a+135b-78p)/256 .
 \tag{8}
$$
在 $p=1,\ b\le1/2$ 的候选闭域，$14a+135b\le 56/5+(647/5)b\le759/10<78$，故 $L_1>L_2$。在 $a,b\ge1/2$ 的候选闭域，逐顶点的精确值如下。

| 顶点 | $L_1$ | $L_2$ | $L_2-L_1$ 的符号 |
|---|---:|---:|:---:|
| $(1/2,1/2)$ | $-25/512$ | $-1/16$ | $-$ |
| $(3/5,1/2)$ | $-15/512$ | $-3/80$ | $-$ |
| $(24/41,22/41)$ | $-27/2624$ | $0$ | $+$ |
| $(1/2,5/9)$ | $-1/64$ | $0$ | $+$ |

等号线在该四边形内的两端为 $(1/2,71/135)$ 和 $(384/647,334/647)$。例如严格内点 $a=b=51/100$ 给 $L_2-L_1=-201/25600$。因此题设要求的点态 $L_1<L_2$ 被反例否定。所需的可行性事实是 $L_1$ 在闭域上严格为负，已由 (7) 得到。

完整定向闭域是三角形，三顶点是 $(3/7,4/7),(24/41,22/41),(2/3,1/3)$，由三条边两两相交得到。$(1/2,5/9)$ 是 $a=1/2$ 截面上的端点。补充诊断值如下。

| 点 | $c$ | $r$ | $L_1$ | $L_2$ |
|---|---:|---:|---:|---:|
| $(24/41,22/41)$ | $5/41$ | $5/41$ | $-27/2624$ | $0$ |
| $(6/11,6/11)$ | $1/11$ | $5/33$ | $-9/704$ | $0$ |
| $(3/5,1/2)$ | $1/10$ | $1/10$ | $-15/512$ | $-3/80$ |
| $(1/2,5/9)$ | $1/18$ | $5/27$ | $-1/64$ | $0$ |
| $(2/3,1/3)$ | $0$ | $0$ | $-19/256$ | $-1/6$ |
| $(3/7,4/7)$ | $0$ | $4/21$ | $-9/448$ | $0$ |

由于 $a+b=\frac7{41}(5a+2b)+\frac3{41}(2a+9b)$，闭域上 $a+b\le46/41$，且等号仅在两个上半平面同时取等的点成立。减小峰值的两个坐标各一个充分小的正量即可在开域内逼近它。若 $a\ge b,\ a+b>1$，则 $a>1/2$，交换方向的 $2b+9a<6$ 蕴含 $2a+9b\le2b+9a<6$ 和 $5a+2b=9a+2b-4a<4$。故并集可将较大坐标放在外变量一侧来检验。等价地，定向与交换的上界函数分别为
$$
 U(a)=\min\{(4-5a)/2,(6-2a)/9\},\qquad
 U^{\rm swap}(a)=\min\{(4-2a)/5,(6-9a)/2\}.
$$
并集满足 $1-a<b<\max(U(a),U^{\rm swap}(a))$，其非空横坐标范围为 $1/3<a<2/3$。对两条最小值分别在 $24/41$ 和 $22/41$ 作一次分支切换，再比较两者，其公共交点在 $6/11$。按 $a$ 递增，四段上边界是 $(4-2a)/5,\ (6-9a)/2,\ (6-2a)/9,\ (4-5a)/2$，分点依次为 $22/41,6/11,24/41$。

### 与四段初等界比较

已审 `ElementarySixThirteenths.lean` 的 `unbalanced_boundary_iff` 使用 $\alpha=1-a,\ \beta=1-b\in[0,1/2]$。在这个共同坐标域内，定向初等条件是 $a<3/5,\ b<E_{\rm elem}(a)$。下表用 $U(a)$ 减初等上界，正值处谱论取得严格扩张。

| $a$ 范围 | $E_{\rm elem}(a)$ | $U(a)-E_{\rm elem}(a)$ |
|---|---:|---:|
| $[28/47,3/5)$ | $(4-5a)/2$ | $0$ |
| $[21/38,28/47)$ | $(8-4a)/11$ | $\min((28-47a)/22,(14a-6)/99)>0$ |
| $[14/27,21/38)$ | $(7-6a)/7$ | $(40a-21)/63$ |
| $[1/2,14/27)$ | $(9-12a)/5$ | $(98a-51)/45<0$ |

第三段在 $a=21/40$ 取等，以上谱论占优，以下初等占优。第四段初等占优。表中两边界夹出的带状区域给出对应的严格差集，并仍限制在共同坐标域和 $a+b>1$。在 $a+b>1$ 的共同坐标域内，两种初等方向均被谱论并集包含。具体地，$a\ge21/40$ 时 $E_{\rm elem}(a)\le U(a)$。$a<21/40$ 时 $U^{\rm swap}(a)=(4-2a)/5$，它减第三段初等式得 $(16a-7)/35>0$，减第四段初等式得 $2a-1\ge0$。再交换一次即覆盖另一个初等方向。初等的两侧并集上边界可用 $\max(E_{\rm elem}(a),E_{\rm elem}^{-1}(a))$ 表示，定义区间为 $[1/2,3/5]$；反函数适用是因为四段首尾相接且斜率均负。两曲线在 $a=7/13$ 的对角点换序。从左至右，初等并集的六段上边界为 $(4-2a)/5,(8-11a)/4,(7-7a)/6,(7-6a)/7,(8-4a)/11,(4-5a)/2$，中间分点依次为 $24/47,10/19,7/13,21/38,28/47$。这些式子由四段 $E_{\rm elem}$ 及其反函数逐段取大得到。与谱论四段上边界相减可得谱论并集在 $(24/47,28/47)$ 严格较高，在两端的其余区间取等。

沿定向初等边界，$a+E_{\rm elem}(a)$ 的四段斜率按表为 $-3/2,7/11,1/7,-7/5$。最大值由各段端点比较为 $52/47$，在 $a=28/47,b=24/47$ 的闭域端点取得，交换后上确界相同。峰值 $(24/41,22/41)$ 高于定向初等上界 $10/451$，高于交换后的对应上界 $13/287$（以第一坐标为纵坐标）。并且 $46/41-52/47=30/1927>0$，故峰值沿两坐标各退 $0<\eta<15/1927$ 后，仍在两个初等区域之外。这里的最优性是给定行估计和截断法的闭域极值。

## 全部矩形子块与统一节省

固定父块 $(a_0,b_0)\in\mathcal D_{\rm spec}$。写 $c_0=a_0+b_0-1,\ r_0=r(1,a_0,b_0)$，并定义
$$
 \sigma(a_0,b_0)=
 \min\{(r_0-c_0)/2,\ 1-b_0,\ -\max(L_1(1;a_0,b_0),L_2(1;a_0,b_0))\}>0 .
 \tag{9}
$$
父块五行各自的最坏值至多为 $-\sigma$。取 $\lambda,\eta,\delta\ge0$，定义
$$
 a=a_0-\lambda-\delta,\quad b=b_0-\eta-\delta,\quad p=1-\delta,\quad
 c=c_0-\lambda-\eta-\delta .
$$
记 $\Delta$ 为子块相对于父块的变化（本节与前文同余式中的 $\Delta$ 无关）。先把 $r$ 暂换为候选 $R_B,R_A$，在相应候选的边界 $j=c,t=R_i$ 计算。

| 量 | 用 $R_B=b/3$ 时的变化 | 用 $R_A=(p-2a+b)/3$ 时的变化 |
|---|---:|---:|
| $R_i-c$ | $\lambda+2\eta/3+2\delta/3$ | $5\lambda/3+2\eta/3+\delta$ |
| $I_1(c,R_i)$ | $-3\lambda/2-\eta/3-5\delta/6$ | $-5\lambda/6-\eta/3-\delta/2$ |
| $F_{\rm diag}(c,R_i)$ | $-(\lambda+2\eta/3+2\delta/3)/2$ | $-(5\lambda/3+2\eta/3+\delta)/2$ |
| $F_0(c,R_i)$ | $-\lambda-\eta/3-\delta/3$ | $-4\lambda/3-\eta/3-\delta/2$ |

实际 $r-c,I_1(c,r)$ 分别取对应两个候选值的最小值，$F_{\rm diag}(c,r),F_0(c,r)$ 取最大值，故每个方向的单调性穿过 $a=p/2$ 仍成立。$I_0(c)=b-p$ 的变化是 $-\eta$。对 $L_1,L_2$，用
$$
 (p/2-b)_+\le(1/2-b_0)_++\eta+\delta/2 .
$$
这条不等式由 $(x+h)_+\le x_++h$（$h\ge0$）给出，涵盖 $b=p/2$ 两侧。代入 (5) 并收集系数得
$$
 \Delta L_1\le-\frac{25}{128}\lambda-\frac{89}{256}\eta-\frac{57}{256}\delta,\qquad
 \Delta L_2\le-\frac{\lambda}4-\frac{7\eta}8-\frac\delta2 .
$$
例如 $L_1$ 去掉密度项后的变化是
$(-1/4+\nu/2)\lambda+(-5/8+\nu/4)\eta+(-3/8+\nu/4)\delta$，再加密度增量 $\eta/4+\delta/8$ 即得。

对实际 $0\le j\le c+\kappa$，$0\le\kappa\le\sigma/2$，由表得 $r-j\ge r_0-c_0-\kappa\ge\sigma$，所以 $0<r,\ c<r\le b/3<b/2$。特别是 $J\ll D$。固定任一 $r\le t\le b/2$，相对于各子块顶点，$I_0,I_1,F_{\rm diag},F_0$ 的增量至多分别为 $\kappa,\kappa,\kappa/2,\kappa$，谱行由 (5) 的延拓增加至多 $3\kappa/4$。于是五行统一至多 $-\sigma+\kappa\le-\sigma/2$，包括 $-\kappa\le c<0$ 的保留块。若 $c+\kappa<0$，不存在 $j\ge0$。

若还有 $\lambda+\eta+\delta\le c_0+\zeta$，则
$$
 a\ge1-b_0-\zeta,\qquad b\ge1-a_0-\zeta,\qquad p\ge2-a_0-b_0-\zeta.
$$
三个下界在足够小的 $\zeta$ 下均为固定正数。对采用显式对角项的迹公式，$P=P_*/s\gg P_*/D$ 且 $K\ll BD/A$。由于 $t\le b/2$，对保留 $\Delta\ne0,k\ne0$ 的指标，
$$
 \log_N\frac{P|\Delta|}{|k|}
 \ge p+a-b-2t-\chi-O(1/\log N)
 \ge 2-3b_0-\zeta-\chi-O(1/\log N).
$$
末步用 $p+a-2b=1+a_0-2b_0-\lambda+2\eta$ 以及 $\lambda\le c_0+\zeta$。$b_0<4/7$ 给 $2-3b_0>2/7$，所以小膨胀下两指标不同。所有尺度、频率和倒数均在固定多项式范围。二进端点容差 $O(1/\log N)$ 在有限分段仿射式中只改变乘法常数。

因此 (2) 在每个保留子块上的无条件界为
$$
 |S_{\rm box}|\ll_{\Phi,a_0,b_0,\varepsilon}
 \|\beta\|_\infty AB\,N^{-\sigma(a_0,b_0)+\varepsilon}.
 \tag{10}
$$
取得 (10) 时，先按给定 $\varepsilon$ 取 $\kappa,\chi$ 足够小，以支付五行的增量及 (3) 的 $O(\kappa+\chi)$ 损失，再把余下 $\varepsilon$ 分给有限次对数和约数损失。取 $\lambda=\eta=\delta=0$ 便是父矩形的二维非对称三线性定理。一般子块的统一负行裕量如上，不依赖该块离分支切换线有多远。


式 (2) 也给出互反前的三线性和估计。若相位写作 $e_u(P_*h\bar v)$，则由 $v\bar v+u\bar u\equiv1\bmod uv$，
$$
 e_u(P_*h\bar v)=e_v(-P_*h\bar u)e(P_*h/(uv)).
$$
对 $h$ 改号并把补偿相位乘入权，归一化导数由 $P_*J/(AB)\ll N^\kappa$ 控制。于是 (10) 以同一 $\sigma$ 适用在互反前带 $\mu(v)\beta_u$ 的原和。


## 尖锐截断与外层 Poisson

固定 $f_0\in C_c^\infty((0,1))$，并令
$$
 \Lambda_{\le X}(n)=-\sum_{\substack{v\mid n\\v\le X}}\mu(v)\log v,\qquad
 \mathcal R_{Y,Z}(N)=\sum_{n=1}^{N-1} f_0(n/N)\Lambda_{\le Y}(n)\Lambda_{\le Z}(N-n).
$$
先取谱论方向 $(a_0,b_0)\in\mathcal D_{\rm spec}$，$Y=N^{a_0}$、$Z=N^{b_0}$。为了在互反后把 $Y$ 放在外变量一侧，在展开中以 $v\le Z$ 除 $N-n$，以 $w\le Y$ 除 $n$，并写 $F(x)=f_0(1-x)$。令 $d_0=(v,w)$。若 $d_0\nmid N$，两同余不相容。否则写 $v=d_0v'$、$w=d_0w'$、$P=N/d_0$。令 $N-n=vu$，则 $u\equiv P\overline{v'}\pmod{w'}$，按该剩余类作 Poisson 得
$$
 \sum_{u\equiv P\overline{v'}\bmod w'}F(v'u/P)
 =\frac{P}{v'w'}\sum_{h\in\mathbb Z}
 \widehat F\!\left(\frac{Ph}{v'w'}\right)e_{w'}(Ph\overline{v'}).
 \tag{P}
$$
左边可延拓到所有整数 $u$，因为 $F$ 的支撑在 $(0,1)$ 内。依约定模 $1$ 的相位为 $1$。零频中 $\widehat F(0)=\widehat f_0(0)$。以下对非零频应用互反
$e_{w'}(Ph\overline{v'})=e_{v'}(-Ph\overline{w'})e(Ph/(v'w'))$。
于是外变量为 $w'$，分解侧为 $v'$。若 $d_0$ 非平方自由，Möbius 权为零。若 $d_0$ 平方自由，则精确有
$$
 \mu(d_0v')\mu(d_0w')
 =\mu(v')\mu(w')1_{(v',d_0)=1}1_{(w',d_0)=1}.
$$
其中 $\mu(w')$ 并入外层有界系数。两个 $d_0$ 互素筛选正是矩形估计允许的筛选，即使 $(d_0,P)>1$ 也一样。

取固定光滑 $\chi$，在 $(0,1]$ 等于 $1$，在 $[2,\infty)$ 等于 $0$。对 $u\le X$，将 $1$ 写为
$\sum_{i\ge0}[\chi(2^iu/X)-\chi(2^{i+1}u/X)]$，这是逐点望远镜恒等式。对 $v,w$ 各用一次，保留原有的整数截止，每侧只有 $O(\log(2N))$ 个有效二进尺度。记原尺度 $A_0=N^{a_0-\lambda}$、$B_0=N^{b_0-\eta}$、$d_0=N^\delta$。约化尺度 $A=A_0/d_0$、$B=B_0/d_0$，从而
$$
 (a,b,p)=(a_0-\lambda-\delta,\ b_0-\eta-\delta,\ 1-\delta),
 \qquad H=\frac{AB}{P}=N^{a_0+b_0-1-\lambda-\eta-\delta}.
$$
在 $|h|>HN^\zeta$ 的尾部，由 Schwartz 衰减及首项加积分估计，
$$
 \sum_{\substack{h\ne0\\|h|>HN^\zeta}}(1+|h|/H)^{-L}
 \ll_L (1+H)N^{-(L-1)\zeta}\qquad (L>1).
 \tag{P-tail}
$$
事实上若 $HN^\zeta\ge1$，从第一个超过 $HN^\zeta$ 的整数起估计。若 $HN^\zeta<1$，从 $1$ 起估计，此时 $1/H>N^\zeta$。对两种情形，首项的衰减至少为 $N^{-L\zeta}$，积分至多为 $O_L(HN^{-(L-1)\zeta})$。固定比例的尺度常数只改变隐含常数。各外层项数和前因子至多是 $N$ 的固定幂，故 $L$ 可取足够大，使总尾部为任意负幂。

用等于 $1$ 于 $|h|\le HN^\zeta$、支撑在 $|h|\le 2HN^\zeta$ 的光滑截频，按两种符号对剩余频率作二进分块。若某块保留了非零整数频率，则 $1\ll HN^\zeta$ 且 $j=\log_N J\le a+b-p+\zeta+O(1/\log N)$。这给出收缩约束 $\lambda+\eta+\delta\le a_0+b_0-1+\zeta+O(1/\log N)$。取实际 $\zeta$ 小于预留的指数裕量，常数偏移对充分大的 $N$ 可并入该裕量。

在固定比例坐标 $x_1=w'/A,\ x_2=v'/B,\ z=h/J$ 中，除去外因子 $P/(AB)$，式 (P) 中与 Fourier 变换和互反有关的因子为
$$
 (x_1x_2)^{-1}\widehat F(U)e(U),\qquad U=\frac{PJz}{ABx_1x_2}.
$$
任意固定阶的归一化导数只产生有界的倒数坐标与 $U^i\widehat F^{(k)}(U)$，故其半范数一致有界。截频因子因 $J/(HN^\zeta)\ll1$ 也有一致导数界。$\log(d_0v')$、$\log(d_0w')$ 各除以 $\log(2N)$ 后，高阶导数及函数值都一致有界，最后补回两个对数因子。外变量的整数截止并入系数，分解侧的截止按矩形估计中 Type I 的整数区间补全和 Type II 的对数坐标阶跃分离处理，等式在每个整数点成立。

所以每块在乘回 $P/(AB)$ 后至多为 $PN^{-\sigma(a_0,b_0)+\varepsilon_1+O(\zeta)}$，另有固定次对数因子。对 $O(\log^3(2N))$ 个块及 $d_0\mid N$ 求和，用 $\tau(N)\ll_{\varepsilon_2}N^{\varepsilon_2}$ 和 $P\le N$。先按最终 $\varepsilon$ 取足够小的 $\zeta,\varepsilon_1,\varepsilon_2$，再取衰减阶 $L$。非零频总贡献为
$$
 O_{f_0,a_0,b_0,\varepsilon}(N^{1-\sigma(a_0,b_0)+\varepsilon}).
 \tag{NF}
$$
交换 $Y,Z$ 等价于把 $f_0(x)$ 换成 $f_0(1-x)$，积分不变，因此同一论证覆盖 $\mathcal D_{\rm spec}^{\rm swap}$。对于交换区域，用所选合法方向的 $\sigma$。

## 零频卷积与无条件误差

式 (P) 的零频精确等于 $N\widehat f_0(0)\mathcal C(Y,Z;N)$，其中
$$
 \mathcal C(Y,Z;N)=
 \sum_{\substack{v\le Y,\ w\le Z\\(v,w)\mid N}}
   \frac{\mu(v)\mu(w)(v,w)}{vw}\log v\log w .
$$
去掉对数的二元 Dirichlet 级数在 $\Re s,\Re t>0$ 绝对收敛。在素数 $\ell$ 处，原因子为
$1-X_\ell-Y_\ell+\ell\,1_{\ell\mid N}X_\ell Y_\ell$，其中 $X_\ell=\ell^{-1-s}$、$Y_\ell=\ell^{-1-t}$。
提出 $\zeta(1+s)^{-1}\zeta(1+t)^{-1}$ 后，剩余因子为
$$
 1+\frac{(\ell\,1_{\ell\mid N}-1) X_\ell Y_\ell}{(1-X_\ell)(1-Y_\ell)}.
$$
记剩余乘积为 $G_N(s,t)=\sum_{d,e\ge1}g_N(d,e)d^{-s}e^{-t}$。其局部系数在 $(i,j)=(0,0)$ 为 $1$，在恰有一个指数为正时为 $0$，在 $i,j\ge1$ 为
$(\ell\,1_{\ell\mid N}-1)\ell^{-i-j}$。
逐项卷积后得到
$$
 \mathcal C(Y,Z;N)=\sum_{d,e\ge1}g_N(d,e)L_Y(d)L_Z(e),\qquad
 L_X(d)=\sum_{n\le X/d}\frac{\mu(n)\log(dn)}{n}.
 \tag{C}
$$
当 $X/d<1$ 时取空和。对所有 $d$，$|L_X(d)|\ll (1+\log X)^2$，因为非空时 $\log(dn)\le\log X$。

取 $0<\rho<1/2$。由这组局部系数直接求两个几何级数，
$$
 \begin{aligned}
 \sum_{d,e}|g_N(d,e)|(de)^{1/2-\rho}
 &=\prod_\ell\left(1+
 \frac{|\ell\,1_{\ell\mid N}-1|\ell^{-1-2\rho}}{(1-\ell^{-1/2-\rho})^2}\right)\\
 &\ll_{\rho,\varepsilon}N^\varepsilon.
 \end{aligned}
 \tag{G9}
$$
未整除 $N$ 的素数上，局部增量总和收敛。整除 $N$ 的素数上，增量为 $O_\rho(\ell^{-2\rho})$。在足够大的素数上局部因子至多为 $\ell^\varepsilon$，小素数的乘积只改变常数。小 $d,e$ 部分还需要无权估计。将每个局部绝对因子写为 $1+|\ell\,1_{\ell\mid N}-1|/(\ell-1)^2$，得到
$$
 \sum_{d,e}|g_N(d,e)|
 \le C\prod_{\ell\mid N}(1-\ell^{-1})^{-1}
 \le C(\omega(N)+1)\ll 1+\log N .
 \tag{G10}
$$
其中 $C=\prod_\ell(1+1/(\ell-1)^2)<\infty$。把不同素因子依次排为 $\ell_1<\cdots<\ell_{\omega(N)}$，则 $\ell_i\ge i+1$，乘积由 $\prod_i(i+1)/i=\omega(N)+1$ 控制，且 $2^{\omega(N)}\le N$。这两个乘积估计均对素数阶乘及任意素数幂重数一致。

记 $\Phi(T)=(\log T)^{3/5}(\log\log T)^{-1/5}$（$T\ge3$）。Vinogradov–Korobov 型输入为 $M(T)=\sum_{n\le T}\mu(n)\ll T e^{-c\Phi(T)}$。Lee–Leong 定理 1.1 的式 (11) 直接给出带额外 $\log T$ 的估计，减小 $c$ 即得上式。Ford 定理 5 给出同指数对应的无零点区域。 [Lee–Leong，定理 1.1，式 (11)](https://arxiv.org/pdf/2208.06141v5#page=3) · [Ford，定理 5](https://arxiv.org/pdf/1910.08205#page=3)

对 $\mu(n)/n$ 与 $\mu(n)\log n/n$ 作分部求和。两种尾和的边界项及积分分别由
$$
 (1+\log T)e^{-c\Phi(T)},\qquad
 \int_T^\infty (1+\log x)e^{-c\Phi(x)}\,\frac{dx}{x}
$$
控制。置 $u=\log x$，函数 $u^{3/5}(\log u)^{-1/5}$ 最终递增且最终大于 $u^{1/2}$。把积分的指数一分为二，一半用在下限处给出 $e^{-(c/2)\Phi(T)}$，另一半与 $1+u$ 的乘积可积。缩小常数并覆盖有界 $T$ 后，边界项和积分均为 $O(e^{-c_1\Phi(T)})$。同样的尾积分对 $1\le s\le2$ 的 $n^{-s}$ 和 $(\log n)n^{-s}$ 一致。故可令 $s\downarrow1$ 于 $1/\zeta(s)$ 及其负导数两条 Dirichlet 级数。因 $\zeta$ 在 $1$ 有留数为 $1$ 的单极点，
$$
 \sum_{n\le T}\frac{\mu(n)}n=O(e^{-c_1\Phi(T)}),\qquad
 \sum_{n\le T}\frac{\mu(n)\log n}n=-1+O(e^{-c_1\Phi(T)}).
 \tag{VK}
$$

由恒等式
$$
 L_Y(d)L_Z(e)-1=(L_Y(d)+1)L_Z(e)-(L_Z(e)+1)
 \tag{Split}
$$
分别估计两个误差和。第一项按 $d\le\sqrt Y$ 与 $d>\sqrt Y$ 划分。前者有 $Y/d\ge N^{a_0/2}$ 且 $Y/d\le N^{a_0}$。对充分大的 $N$，$\log(Y/d)\ge(a_0/2)\log N$，$\log\log(Y/d)\le 2\log\log N$，故 $\Phi(Y/d)\gg_{a_0}\Phi(N)$。将 $\log(dn)$ 拆成 $\log d+\log n$，由 (VK) 得
$$
 |L_Y(d)+1|\ll(1+\log d)e^{-c_1\Phi(Y/d)}
 \ll_{a_0} (1+\log N)e^{-c_2(a_0)\Phi(N)} .
$$
乘 $\sup_e|L_Z(e)|$ 及 (G10)，全部固定次对数因子因 $\log\log N=o(\Phi(N))$ 由减小指数常数吸收。后者有
$$
 \sum_{d>\sqrt Y,\,e\ge1}|g_N(d,e)|
 \le Y^{-(1/2-\rho)/2}\sum_{d,e}|g_N(d,e)|(de)^{1/2-\rho}
 \ll_{\rho,\varepsilon}Y^{-(1/2-\rho)/2}N^\varepsilon.
$$
两个 $L$ 因子只造成固定次对数。取 $\rho=1/4$ 及 $0<\varepsilon<\min(a_0,b_0)/16$，该尾给出固定负幂。对 (Split) 的第二项，按 $e\le\sqrt Z$ 与 $e>\sqrt Z$ 作同样的两段估计，分别得到 $O(e^{-c_2(b_0)\Phi(N)})$ 和带对数因子的 $O(Z^{-1/8}N^\varepsilon)$。因此
$$
 \mathcal C(Y,Z;N)=G_N(0,0)+O_{a_0,b_0}(e^{-c_0\Phi(N)})
$$
对某个 $c_0=c_0(a_0,b_0)>0$ 成立。这里用 (G10) 乘无零点区域误差，用 (G9) 吸收大 $d,e$ 的尾部。

绝对收敛允许在 $s=t=0$ 逐因子求值，
$$
 G_N(0,0)=\mathfrak S(N)=
 \prod_{\ell\mid N}(1-\ell^{-1})^{-1}
 \prod_{\ell\nmid N}\left(1-\frac1{(\ell-1)^2}\right).
$$
若 $N$ 为奇数，$\ell=2$ 是第二积中的零因子。$\ell=2$ 的局部绝对系数和为 $2$，仍适用 (G9)、(G10)，整个论证没有除以 $\mathfrak S(N)$。在 (NF) 取 $\varepsilon<\sigma/2$，再用 $\Phi(N)=o(\log N)$ 吸收非零频误差。无条件得到
$$
 \mathcal R_{Y,Z}(N)
 =N\widehat f_0(0)\mathfrak S(N)
 +O_{f_0,a_0,b_0}\!\left(N e^{-c_0(\log N)^{3/5}(\log\log N)^{-1/5}}\right).
$$

## RH 下的幂次强化

在 RH 下，Littlewood 的估计 $M(T)\ll_\rho T^{1/2+\rho/2}$ 给出 (VK) 两式的误差 $O_\rho(T^{-1/2+\rho})$，其中 $0<\rho<1/2$。具体而言，分部求和积分由 $\int_T^\infty(1+\log x)x^{-3/2+\rho/2}\,dx$ 控制，$\log T$ 可用 $T^{\rho/2}$ 吸收。极限常数仍为 $0,-1$。 [Soundararajan，§1，式 (1)](https://arxiv.org/pdf/0705.0723#page=1) · [Titchmarsh，定理 14.25(C)](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf)

故对所有 $d\ge1$，
$$
 L_Y(d)+1\ll_\rho (1+\log d)Y^{-1/2+\rho}d^{1/2-\rho}.
$$
对于 $Y/d\ge3$，此式由两条求和界给出；$1\le Y/d<3$ 时只含有限项；$Y/d<1$ 时左边为 $1$，右边覆盖该值。对 $L_Z(e)+1$ 亦然。由 $(1+\log d)d^{1/2-\rho}\ll_\rho d^{1/2-\rho/2}$、(Split) 和以 $\rho/2$ 为参数的 (G9)，两误差项之和至多
$$
 \ll_{\rho,\varepsilon_1}N^{\varepsilon_1}
 \big[(1+\log Z)^2Y^{-1/2+\rho}+Z^{-1/2+\rho}\big].
$$
对任意给定 $\varepsilon>0$，取 $\rho$ 使 $N^{\rho\max(a_0,b_0)}\le N^{\varepsilon/3}$，再用 $\varepsilon_1=\varepsilon/3$，并将对数因子计入其余损失。与 (NF) 合并，得
$$
 \mathcal R_{Y,Z}(N)=N\widehat f_0(0)\mathfrak S(N)
 +O_{f_0,a_0,b_0,\varepsilon}(N^{1-\sigma_*(a_0,b_0)+\varepsilon}),\qquad
 \sigma_*=\min\{\sigma(a_0,b_0),a_0/2,b_0/2\}.
$$


## 三条截断射线

- 对称截断 $Y=Z=N^{6/11-\eta}$，取 $0<\eta<1/22$。三条半平面的左侧分别为 $12/11-2\eta,\ 42/11-7\eta,\ 6-11\eta$，依次满足 $>1,<4,<6$。当 $\eta$ 足够小时，式 (9) 给 $\sigma=11\eta/8$。
- 峰值方向 $Y=N^{24/41-\eta},\ Z=N^{22/41-\eta}$，取 $0<\eta<5/82$。对应三式为 $46/41-2\eta>1,\ 4-7\eta<4,\ 6-11\eta<6$。因此 $YZ=N^{46/41-2\eta}$，取 $\eta=\varepsilon/2$ 得 $YZ=N^{46/41-\varepsilon}$（$0<\varepsilon<5/41$）。当 $\eta$ 足够小时，$\sigma=7\eta/6$。
- 端角方向 $Y=N^{3/5-\eta},\ Z=N^{1/2+\eta}$，取 $0<\eta<3/70$。对应三式为 $11/10>1,\ 4-3\eta<4,\ 57/10+7\eta<6$。当 $\eta$ 足够小时，$\sigma=\eta/2$。

三条射线均适用无条件渐近式和 RH 幂次强化。以上三条近端 $\sigma$ 等式来自式 (9)。主导量在对称端是 $-L_2$，在乘积端是 $\min(7\eta/6,11\eta/8)$，在端角是 $(r_0-c_0)/2$。其余量在相应端点保持固定正值，或已包含在所写最小值内。

## 配套 Lean 证书

`UnconditionalAsymmetricGoldbach.lean` 直接导入项目中两份已审证书。它在有理数上核验截断极小极大式、五行的精确可行性、分支次序及反例、顶点、初等边界、统一子块裕量与对角排除，并核验零频的分割恒等式和带权尾不等式骨架。正文的指数论证使用实数上的同一有限组仿射恒等式、分支与不等式。谱大筛与 Vinogradov–Korobov 界是正文明确采用的解析输入。Littlewood–Mertens 界只用于 RH 强化。

在题给项目的 `lean` 目录中，用已经构建的两份已审模块与 Mathlib 执行下列 PowerShell 命令。令 `$certificate` 指向交付的证书文件。

```powershell
$project = (Get-Location).Path
$libs = @((Join-Path $project '.lake/build/lib/lean'))
$libs += @(Get-ChildItem -LiteralPath '.lake/packages' -Directory |
    ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
    Where-Object { Test-Path -LiteralPath $_ })
$env:LEAN_PATH = $libs -join [IO.Path]::PathSeparator
lean --version
lean -DwarningAsError=true --trust=0 $certificate
```

证书逐条执行 `#print axioms`，标准公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`。
