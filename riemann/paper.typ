#set document(title: "从惰性素数的单边估计到黎曼猜想", author: "OpenAI Codex（中文编写）", description: "Levent Alpöge 证明的中文精简讲义，依据 2026 年 11 月的可读 Lean 版本。", date: datetime(year: 2026, month: 11, day: 29))
#let ink = rgb("#202a30")
#let blue = rgb("#184c61")
#let gray = rgb("#4e5c64")
#let rule = rgb("#bdcbd0")
#let serif = ("Libertinus Serif", "Noto Serif SC", "Source Han Serif SC", "SimSun")
#let sans = ("Noto Sans SC", "Source Han Sans", "Microsoft YaHei")
#set page(width: 176mm, height: 250mm, margin: (x: 18mm, top: 18.5mm, bottom: 17.5mm),
  header: context { if counter(page).get().first() > 1 { set text(font: sans, size: 8pt, fill: gray); [Alpöge 的黎曼猜想证明 #h(1fr) 中文精简讲义]; v(4pt); line(length: 100%, stroke: .4pt + rule) } },
  footer: context { set text(size: 9pt, fill: gray); align(center, counter(page).display("1")) })
#set text(font: serif, size: 12pt, lang: "zh", region: "CN", fill: ink)
#set par(justify: true, leading: .90em, spacing: .96em)
#show heading.where(level: 1): set text(font: sans, size: 16.8pt, weight: "bold", fill: blue)
#show heading.where(level: 1): set block(above: 0pt, below: 10pt)
#show math.equation: set text(font: "New Computer Modern Math")
#show math.equation.where(block: true): set block(above: 6.5pt, below: 6.5pt)
#show link: set text(fill: blue)
#show raw: set text(font: ("DejaVu Sans Mono", "Consolas"), size: .84em)
#let tag(x) = text(font: sans, weight: "bold", fill: blue, x)
#let refs(x) = block(above: 9pt, text(size: 9.2pt, fill: gray, x))
#let band(x) = block(width: 100%, fill: rgb("#f0f5f6"), inset: (x: 9pt, y: 7pt), stroke: (left: 1.6pt + blue), x)
#let official = "https://leanprover-community.github.io/blog/posts/riemann-hypothesis/"
#let mit = "https://math.mit.edu/~drew/shortgrh/"
#let outlinepdf = "https://math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/rh-outline.pdf"
#let original = "https://alpo.ge/remark.pdf"
#let project = "https://github.com/lsernau/grh-lean"
#let sha = "72fead102f663d5c7a407964a13dc0cf9d977207"
#let src(p, n, body) = link(project + "/blob/" + sha + "/grh/src/" + p + ".lean#L" + str(n), body)
#let Reop = math.op("Re")
#let Imop = math.op("Im")
#let Resop = math.op("Res")
#let tr = math.op("tr")

#text(font: sans, size: 9.5pt, fill: gray)[解析数论　·　形式化数学]
#v(3pt)
#text(font: sans, size: 22pt, weight: "bold", fill: ink)[从惰性素数的单边估计到黎曼猜想]
#v(3pt)
#text(size: 13.8pt, fill: blue)[Levent Alpöge 证明的中文精简讲义]
#v(3pt)
#text(size: 9.4pt, fill: gray)[原证明　Levent Alpöge（与 Claude 合作）　｜　中文编写　OpenAI Codex]
#line(length: 100%, stroke: .6pt + rule)

#tag[摘要]　若 $zeta(s)$ 在临界线右边有一个零点，它会在一个加权素数和的积分变换中留下极点。引入适当的二次特征后，这个极点无法抵消。于是问题归结为给素数和的余项建立单边上界。证明上界时，几何构造产生一族向量。这族向量的平方体积一方面受惰性素数的整除性压低，另一方面受乘积公式约束。比较两边，消去同一个主项，便得到所需的指数 $-1/2+epsilon$。

#band[#tag[定理]　设 $zeta(rho)=0$ 且 $0<Reop rho<1$，则 $Reop rho=1/2$。同一证明还表明，对任意狄利克雷特征 $chi$，其 $L(s,chi)$ 在这个开带中的零点也满足 $Reop s=1/2$。]

#tag[证明的两次比较]　先看估计如何变成零点结论。余项的 Mellin 变换在实轴上的留数有确定的符号，而越过收敛边界将要求相反的符号。再追问估计从何而来。在同一个算术格上比较平方体积的上下界，两边共同的大项 $h$ 消去，余下的量恰好控制素数和。

#align(center, text(size: 10.7pt, fill: blue)[#link(<cancel>)[平方体积的上下界]　→　#link(<conclusion>)[素数余项的单边上界]　→　#link(<landau>)[右半平面无零点]])

第 1–4 节从单边估计推出无零点。第 5–9 节从几何定理 A、B、C 推出主不等式。第 10 节给出指数并回到 $zeta$。本文展开两次比较的推导，引用二次扭曲的零密度定理及 A、B、C 的深层证明。各节末的链接直接定位到同一版本的 Lean 源码。

#refs[依据 2026 年 11 月 25 日公开的#link(project + "/tree/" + sha + "/grh")[可读版形式证明]，并参照 Michael O. Rubinstein 的#link(outlinepdf)[讲义 v1.5.7]（11 月 29 日，49 页）。#link(official)[原证明核验声明]。]

#pagebreak()
= 1　一个能分辨素数的余项 <weights>

先取 $Q=18480$。当要处理任意给定模数时，再把 $Q$ 扩为 $18480$ 的适当倍数。取素数 $d equiv Q/2-1 mod Q$，置 $K=QQ(sqrt(-d))$。这里 $d equiv 7 mod 8$，且 $d$ 与 $Q$ 互素。记 $chi_(d)(n)=(n/d)$ 为勒让德符号，$Lambda$ 为冯·曼戈尔特函数，即 $Lambda(p^j)=log p$（$p$ 素，$j>=1$），其余处为零。

对 $q=Q$ 或 $q=1$，令 $lambda_(q)(n)$ 等于 $Lambda(n)(1-chi_(d)(n))$ 在同余类 $n equiv 1 mod q$ 上的限制，其余处取零。若 $p$ 在 $K$ 中分裂，$chi_(d)(p)=1$，它的所有幂都消失。若 $p$ 惰性，$chi_(d)(p)=-1$，它的奇数次幂有权 $2log p$，偶数次幂消失。分歧素数 $p=d$ 的各次幂在符合模条件时有权 $log d$。

#tag[例]　$Q=18480$、$d=9239$ 时，$phi(Q)=3840$。在下表中，先用 $n$ 的素数分解求 $Lambda(n)$，再用模 $d$ 的欧拉判别法求符号。

#align(center, table(columns: (auto,auto,auto,auto), align: center, inset: (x: 8pt,y: 3.2pt), stroke: none,
  table.hline(stroke: .6pt + rule), table.header([$n$], [$chi_(d)(n)$], [$lambda_(1)(n)$], [$lambda_(Q)(n)$]), table.hline(stroke: .4pt + rule),
  [$19$], [$-1$], [$2log 19$], [$0$], [$19^2$], [$1$], [$0$], [$0$],
  [$18481$], [$1$], [$0$], [$0$], [$258721$], [$-1$], [$2log 258721$], [$2log 258721$], table.hline(stroke: .4pt + rule)))

对 $y>=1$ 定义平滑和及其余项（省略固定的下标 $d$）
$ S_(q)(y)=sum_(n<=y) lambda_(q)(n) (1/n-1/y), quad R_(q)(y)=S_(q)(y)-(log y)/(phi(q))-c_q. $
常数 $c_q$ 取到使 $R_(q)(y) arrow.r 0$。固定模数的素数定理给出这个极限，下一节给出等价的 Laurent 展开定义。构造的目标是对每个固定的 $Q,d$ 和每个 $epsilon>0$ 证明，所有充分大的 $y$ 都满足
$ R_(Q)(y) <= y^(-1/2+epsilon). $ <goal>

#refs[Lean 对照　#src("New/Reduction/Zeros/PrimeError", 215)[加权和与常数]　·　#src("New/Reduction/OneSidedBound", 200)[单边估计的完整量词]。]

#pagebreak()
= 2　零点怎样成为留数 <transform>

令 $ell_(psi)(s)=frac(L'(s,psi),L(s,psi))$。当 $Reop s>1$ 时，可以对 Euler 乘积取对数导数。对模 $q$ 的全部特征求平均，正交关系恰好挑出 $n equiv 1 mod q$。因而
$ A_(q)(s) := sum_(n>=1) frac(lambda_(q)(n),n^s)
   = 1/(phi(q)) sum_(psi " mod " q) (ell_(psi chi_d)(s)-ell_(psi)(s)). $
只选同余类 1 有一个作用。平均式里的每个特征系数都是 1，所以同一家族中不同函数共享零点时，重数相加。

写 $Phi_(q)(s)=integral_1^infinity R_(q)(y)y^(-s) dif y$。由绝对收敛可在 $Reop s>1$ 逐项积分。由于
$ integral_n^infinity (1/n-1/y)y^(-s) dif y = n^(-s)/(s(s-1)), $
再积去 $log y$ 和常数，得到亚纯延拓式
$ Phi_(q)(s)= frac(A_(q)(s),s(s-1))-frac(1,phi(q)(s-1)^2)-frac(c_q,s-1). $ <mellin>
主特征的极点给出 $A_(q)(s)=frac(1,phi(q)(s-1))+a_0+O(s-1)$。取 $c_q=a_0-1/phi(q)$，上式在 $s=1$ 的两项负次幂便同时消失。

对 $0<Reop z$、$z!=1$，令 $N(z)$ 为所有 $L(s,psi)$ 在 $z$ 的零点重数之和，$N_(d)(z)$ 对 $L(s,psi chi_d)$ 定义相同。若 $L$ 在 $z$ 有 $k$ 重零点，则 $L'/L$ 的留数为 $k$。代入前式得
$ Resop_(s=z) Phi_(q)(s) = (N(z)-N_(d)(z))/(phi(q) z(1-z)). $ <residue>
除可去点外，这些奇点都是一阶极点。特别地，实数 $0<u<1$ 满足 $u(1-u)>0$。只要所选 $d$ 的扭曲家族在 $u$ 处无零点，$Phi_q$ 在此处的留数就非负。以下论证直接使用这个局部性质，无需求和所有零点。

#refs[Lean 对照　#src("New/Reduction/Zeros/PrimeError", 293)[积分恒等式]　·　#src("New/Reduction/Zeros/PrimeError", 414)[亚纯性与留数]。]

#pagebreak()
= 3　Landau 论证为什么只用上界 <landau>

固定 $1/2<beta<1$ 和 $H>=0$。暂取一个 $d$，使得模 $Q$ 的所有扭曲 $L(s,psi chi_d)$ 在 $Reop s>=beta$、$|Imop s|<=H$ 的区域无零点。再设 $y>=Y$ 时 $R_(Q)(y)<=y^(beta-1)$。我们证明普通家族在 $Reop s>beta$、$|Imop s|<=H$ 中也没有零点（$s=1$ 单独处理）。

取差 $g(y)=y^(beta-1)-R_(Q)(y)$，在 $[Y,infinity)$ 上有 $g>=0$。它的 Mellin 积分在右方等于
$ F(s)=integral_Y^infinity g(y) y^(-s) dif y = 1/(s-beta)-Phi_(Q)(s)+E(s), $
其中 $E$ 来自有限区间，故为整函数。令 $sigma_c$ 为上式积分的收敛横坐标。如果 $sigma_c>beta$，Landau 定理指出 $F$ 在实点 $sigma_c$ 必奇异。

#tag[收敛边界的理由]　在实数 $a>sigma_c$ 处，第 $k$ 阶导数乘上 $(-1)^k$ 等于对 $g(y)(log y)^k y^(-a)$ 积分，非负。如果 $F$ 在 $sigma_c$ 附近全纯，可取足够靠近它的 $a$，使 Taylor 圆盘越过 $sigma_c$。沿实轴向左取 $a-t<sigma_c$，该 Taylor 级数的各项非负。单调收敛允许把求和移进积分，得到 $g(y)y^(-(a-t))$ 可积，与收敛横坐标的定义矛盾。

另一方面，$F$ 的亚纯式表明，此奇点至多是一阶极点。由 $g>=0$，从右逼近时 $F$ 非负，极点的留数必为正。因此 $Phi_Q$ 在同一点应有负留数。但在 $beta<u<1$，上节算出的留数非负。在 $u>=1$，普通与扭曲 $L$ 函数的经典非消失性以及 $s=1$ 的消项给出全纯性。矛盾说明 $sigma_c<=beta$。

于是 $Phi_Q$ 在右半平面 $Reop s>beta$ 全纯。在指定高度范围内 $N_(d)(z)=0$，留数公式随即给出 $N(z)=0$。这个推导只用了 $R_Q$ 的上界。

#refs[Lean 对照　#src("Lib/Analytic/Landau", 217)[Landau 引理]　·　#src("New/Reduction/Zeros/Criterion", 37)[从单边估计到半平面无零点]。]

#pagebreak()
= 4　按给定零点选择二次扭曲 <density>

假定某个模 $Q$ 的 $L$ 函数在 $rho$ 有零点，$1/2<Reop rho<1$。取 $1/2<beta<Reop rho$，置 $H=|Imop rho|$。第 3 节需要一个 $d$ 同时避开模 $Q$ 的全部特征在这个区域产生的扭曲零点。

#band[#tag[引用的零密度定理]　给定上述 $Q,beta,H$，存在素数 $d equiv Q/2-1 mod Q$，使每个模 $Q$ 的特征 $psi$ 都满足，只要 $Reop s>=beta$ 且 $|Imop s|<=H$，即有 $L(s,psi chi_d)!=0$。]

这个选择可以用计数理解。写 $beta=1/2+9delta$。在 $Q,H,delta$ 固定时，证明给坏素数 $d<=X$ 的个数一个 $O_(Q,H,delta)(X^(1-delta/2))$ 上界。同时，指定既约同余类中有渐近于 $X/(phi(Q)log X)$ 个素数。前一数量与后一数量之比趋于零，所以同一素数能避开有限个特征的全部坏情形。

零密度估计的证明把盒内零点转为平滑特征和上的一个大值条件，用 Möbius 函数加权的截断和近似 $1/L$。零点迫使这个近似在某处有足够大的偏差。对二次扭曲求平均时，特征和估计限制了产生这种偏差的扭曲数。本文引用该估计，完整推导在本节末的源码中。

#tag[量词的顺序]　先固定 $rho,beta,H$，再选 $d$。几何部分对每个固定的合格 $d$ 给出单边估计。取 $epsilon=beta-1/2$，指数就成为 $beta-1$。让 $y$ 趋于无穷时 $d$ 始终固定，允许估计生效的门槛依赖 $d$。第 3 节于是给出 $N(rho)=0$，与假定矛盾。

对 $zeta$，取模 $18480$ 的主特征即可。其 $L$ 函数是 $zeta(s)product_(p divides Q)(1-p^(-s))$。在 $Reop s>0$ 时，$|p^(-s)|<1$，这些有限因子都非零。因而排除该主特征在临界线右边的零点，也就排除了 $zeta$ 的对应零点。剩余的任务是给出上节所用的单边估计。

#refs[Lean 对照　#src("Lib/Analytic/QuadraticTwist", 796)[同时选择无零点的二次扭曲]　·　#src("New/Reduction/Zeros/Criterion", 37)[选择与判据的连接]。]

#pagebreak()
= 5　把素数和放进两个尺度 <scales>

给定充分大的整数 $x$，取辅助量 $x_1,b$，置 $a=x b$、$L=log b$。尺度满足 $x^(10^6)<=x_1$、$x_1^(10^6)<=b$、$L^100<=x$。在相应 CM 数域的 $f$ 个无穷位中，取两组位置 $Phi_a,Phi_b$，它们在模 $Q$ 下分别属于 $1,-1$ 类。记 $A_0=|Phi_a|$、$B_0=|Phi_b|$。数据构造保证
$ f=phi(Q) A_0, quad B_0>0, quad A_0/B_0<=L. $
活动方向在 $Phi_a$ 上取导数阶 $a$。另一些方向的权重函数 $kappa$ 在 $Phi_b$ 上取 $a/x=b$，在其余位置一律取 $a/x_1$。

令 $w(n)=lambda_(1)(n)$。在单位剩余类 $tau$ 处，每个有效 $n$ 的贡献为
$ w(n)(a/n-kappa(-n tau))_+, quad v_+=max(v,0). $
固定 $n$ 并让 $tau$ 遍历 $Phi_a$，乘以 $-n$ 将它双射到模 $Q$ 的 $-n$ 类。辅助模数的素因子都分裂，对这笔和贡献为零。于是 $n equiv 1 mod Q$ 时恰有 $B_0$ 项采用截止 $x$，其他项一律采用 $x_1$。注意
$ (a/n-a/z)_+=a (1/n-1/z)_+. $
故把所有贡献相加后，恰得 $a[A_0 S_(1)(x_1)+B_(0)(S_(Q)(x)-S_(Q)(x_1))]$。把每个 $S$ 换成前文的 $R$ 和期望项，两个模 $Q$ 的常数抵消。其余期望项正是
$ a[A_(0)(log x_1+c_1)+B_(0)(log x-log x_1)/phi(Q)]. $
这也是按权重几何平均算出的总主贡献，因为 $sum_sigma log kappa(sigma)=f log(a/x_1)-B_0 log(x/x_1)$。从总和中扣除该贡献，定义几何余项 $r$，得到精确等式
#band[$ r=a[B_(0)(R_(Q)(x)-R_(Q)(x_1))+A_0 R_(1)(x_1)]. $] <twoscale>
这样，真正难估计的 $R_(Q)(x)$ 出现在小尺度上。后两项的自变量 $x_1$ 足够大，可以用固定模数的经典素数定理控制。

#refs[Lean 对照　#src("New/Reduction/Data/Magnitudes", 112)[各位置的权重]　·　#src("New/Reduction/PrimeSums", 177)[两个尺度的精确恒等式]。]

#pagebreak()
= 6　定理 A 与向量的长度 <short>

几何构造给出源空间 $S$、它的整形式、目标空间 $V$（维数 $D$），以及有限群 $G$ 的平移作用。记 $P:S arrow.r V$ 为归一化 Poincaré 映射。把没有额外扭曲的 $m$ 次 theta 提升的复合记作 $Theta_1$。它对一个目标向量给出可在各复嵌入 $sigma$ 处测量长度的向量。数据中有一个非负实数 $h$，记录多余方向的共同贡献。记
$ E_0=f a L^3, quad E=f a L^4. $

#band[#tag[定理 A（引用）]　存在张成 $S$ 的整形式族，使每个成员 $v$ 对所有 $g in G$ 和 $sigma$ 满足
$ ‖Theta_(1)(g P v)‖_sigma^2 <= exp(h-m r+E). $
从有限个平移 $T$ 的整形式像中抽取向量，其对数指数代价至多 $2 |T| dim(S) E_0$。]

#tag[素数如何进入范数]　在复乘（CM）位置取高阶导数时，惰性素数 $p$ 的 Frobenius 作用把一个坐标 $tau$ 与另一个坐标 $-p^j tau$ 配对。对奇数 $j$，整除增益与两种处理该配对所需的代价有关。扣除较小的一项后，每份增益的形状是
$ a/p^j-min(a/p^j,kappa(-p^j tau))=(a/p^j-kappa(-p^j tau))_+. $
这解释了第 5 节的正部函数。完整的整除估计还控制取整、分歧素数、坏素数和格的指数。把可保证的素数因子除去后，得到仍能张成源空间的整形式族。

在复数一侧，高斯范数令单项式 $z^j$ 的平方范数为 $j!$。周期 $Omega$ 给导数阶 $j$ 带来线性项 $j log(M/Omega)$，其中 $M$ 是归一化因子。Chowla–Selberg 公式给出的常数与素数和的 $c_1=ell_(chi_d)(1)-gamma-1$ 匹配，$gamma$ 是欧拉常数。两条 theta 提升链的 seesaw 恒等式把积分描述换成可计算的正定格有限和。每次提升积累一份 $r$，共得到 $-m r$。

#refs[Lean 对照　#src("New/Reduction/ShortAndEnough", 254)[整短形式张成性]　·　#src("New/Reduction/ShortAndEnough", 373)[指数上界]　·　#src("New/Reduction/PrimeSums", 295)[主项非负]。]

#pagebreak()
= 7　定理 B 与平移的个数 <span>

若短向量都落在一条直线上，再好的长度上界也不能约束一个 $D$ 维空间的体积。覆盖过少会让体积下界失效，选取过多又会让定理 A 的指数代价变大。这两点由一个带数量限制的张成结论同时解决。

#band[#tag[定理 B（引用）]　$D>0$，存在有限子集 $T subset G$ 使
$ |T| dim(S)<=5D log(1+2b^2), $
$ dim(sum_(g in T) g P(S)) >= (1-4/b^2)D. $]

其证明估计不同平移像平均重叠多少。在完整源空间上记所用映射为 $P_0$，令 $B=sum_(g in G)g P_0 P_0^* g^(-1)$。对任意子空间 $W$，其正交投影记作 $Pi_W$。Hilbert–Schmidt 范数的迹公式给出
$ sum_(g in G) ‖Pi_W g P_0‖_("HS")^2 = tr(Pi_W B), $
$ ‖B‖_("HS")^2=|G| sum_(g in G) ‖P_0^* g P_0‖_("HS")^2. $
第一式量出所有平移在 $W$ 中的总投影。第二式把它的二阶信息化为不同平移像的相关性。展开 Poincaré 级数并作 Poisson 求和，可以控制右端。另一个目标维数估计中出现相反的质量因子，两个估计相乘时该因子抵消。

有了二阶矩，取 $W$ 为当前已张成空间的正交补。只要缺失的比例仍大，就能找到一个平移，使像在 $W$ 上有足够投影。逐次选取，使缺失维数按比例下降，从常数比例降到 $O(b^(-2))$ 只付对数因子。最后限制到 $S$，补计删去的维数，得到定理中的 $4/b^2$。

取定理 A 的整短形式，经这些平移后，从它们的像中选一组线性无关向量 $y_1,…,y_n$ 张成同一子空间。于是 $(1-4/b^2)D<=n<=D$。这些向量同时具备定理 A 的长度控制和定理 C 所需的独立性。

#refs[Lean 对照　#src("New/Spanning/Unfolding/MomentBounds", 441)[二阶矩的解析估计]　·　#src("New/Reduction/ShortAndEnough", 448)[带平移个数限制的张成定理]。]

#pagebreak()
= 8　定理 C 与平方体积的下界 <long>

对上一节的 $y_i$，在复嵌入 $sigma$ 处取提升像的 Gram 矩阵 $H_sigma$。$det H_sigma$ 是这些向量张成的平行多面体的平方体积。用 $c$ 表示所有嵌入处该行列式的对数上界。指数代价 $delta$ 有具体含义。在每个素数 $ell$ 上，若一个整矩阵使向量变成当地的整形式，且其行列式的 $ell$ 进赋值至多 $delta_ell>=0$，则可取 $delta>=sum_ell delta_ell log ell$，其中局部界须适用于相应嵌入。

#band[#tag[定理 C（引用）]　若 $y_1,…,y_n$ 线性无关且 $n>=(1-4/b^2)D$，它们的平方体积与指数满足上述界，则
$ D(h-3E)<=c+2delta. $]

#tag[系数 2 的来源]　换基矩阵 $U$ 将 $H$ 变成 $U^* H U$，行列式增大 $|det U|^2$ 倍。取对数便出现两倍的指数。用实向量 $(2,0),(1,3)$ 验算，其 Gram 矩阵的对角为 $4,10$，非对角为 $2$，故平方体积为 $36<=40$。若将两个向量分别乘以 2 和 3，新平方体积是 $36 times 6^2$，对数差恰为 $2log 6$。

证明下界时，先用受控的辅助整形式把独立族补成基，再对提升的 Gram 行列式使用数域的乘积公式。对未扭曲的行列式 $Z(1)$，每个有限位都可以用一个导子与该位互素的扭曲 $xi$ 去估计比值 $frac(Z(1),Z(xi))$。选取 $xi$ 时允许依赖有限位，乘积公式所作用的全局量始终固定。

沿提升链分解行列式，会出现 Hecke $L$ 特殊值之比。它们的分母与整格投影产生的同余数有关。形式证明用 Galois 表示、Selmer 群和有限层 Euler 系统控制这些分母，再把各位代价合并。定理 C 中 $D h$ 的尺度由这一步恢复。普通欧氏空间中一个行列式大于零，远不足以给出这个算术下界。

#refs[Lean 对照　#src("New/Determinant/Twist/LongForms", 59)[补全基所用的辅助形式]　·　#src("New/Determinant/Twist/LongForms", 180)[行列式比值的高度]　·　#src("New/Determinant/Twist/LongForms", 214)[定理 C]。]

#pagebreak()
= 9　消去共同主项 <cancel>

现在把 A、B、C 都用在同一组 $y_1,…,y_n$ 上。本节给出不等式的全部代数推导。定理 A 控制每个提升向量的平方范数。Hadamard 不等式用各平方范数的乘积控制 Gram 行列式，于是可取
$ c=n(h-m r+E). $
同一批向量的指数由 A 和 B 控制，可取
$ delta=2 |T| dim(S) E_0 <=10D log(1+2b^2) E_0. $
另一方面，B 所给的 $n>=(1-4/b^2)D$ 恰好允许调用 C。把上面的 $c$ 代入 C 并移项，得到
$ D(h-3E) <= n(h-m r+E)+2delta, $
$ n m r <= (n-D)h+(3D+n)E+2delta. $
由于 $h>=0$ 且 $n<=D$，右端第一项非正，可以直接舍去。这里即使 $h$ 的数值远大于其余项，符号仍然足够。$b$ 充分大时 $n>=D/2>0$，所以
$ m r <= 7E+(4delta)/D <= 7 f a L^4+40log(1+2b^2) f a L^3. $
这里的 7 来自 $3D/n+1<=7$。又 $log(1+2b^2)<=3L$ 对充分大的 $b$ 成立，右端至多 $127 f a L^4$。继续增大 $b$ 使 $L>=127$，即得主不等式
#band[$ m r <= f a L^5. $] <star>

将第 5 节的表达式代回，除以正数 $m a B_0$，先解出 $R_(Q)(x)$。再以 $A_0/B_0<=L$、$f=phi(Q) A_0$ 并对大尺度的余项取绝对值，得到
$ R_(Q)(x)<= (phi(Q)L^6)/m + |R_(Q)(x_1)| + L |R_(1)(x_1)|. $ <prebound>
这个式子里的 $L^6$ 有两层来源。前五次幂是体积比较允许的误差，第六次幂来自两组无穷位的数量比。除数 $m$ 则来自 $m$ 次提升积累的同一个素数余项。

#refs[Lean 对照　#src("New/Reduction/MainInequality", 87)[主不等式及其证明]　·　#src("New/Reduction/OneSidedBound", 33)[解出小尺度上的余项]。]

#pagebreak()
= 10　平方根指数与临界线 <conclusion>

固定 $0<eta<1/100$。对每个充分大的整数 $x$，可选出第 5 节的数据，还能同时满足
$ sqrt(x)<=m<=2sqrt(x), quad L<=2x^eta, quad log x_1>=x^(eta/12). $
其中 $m$ 是二的幂。这个规模与提升的误差有关。例如，比较算子的累计代价有阶 $O(f m^2 b L^2)$。由于 $a=x b$，令 $m$ 与 $sqrt(x)$ 同阶便可把含 $m^2$ 的损失收入 $f a$ 乘若干对数幂的预算，同时保留相除时的 $x^(-1/2)$。

固定 $Q,d$，经典素数定理的误差给出任意次反对数衰减。具体而言，对任意 $K>0$，$R_(Q)(z)$ 与 $R_(1)(z)$ 的绝对值最终都至多 $(log z)^(-K)$。取 $K>=24/eta$，在 $z=x_1$ 时便都至多 $x^(-2)$。代入上一节最后一式，得
$ R_(Q)(x) <= 64 phi(Q) x^(-1/2+6eta)+x^(-2)+2x^(eta-2)
  <= (64phi(Q)+3)x^(-1/2+6eta). $

还须覆盖所有实数 $y$。对 $y>=2$，平滑核给出 $R_(Q)(y)-R_(Q)(floor(y))<=26/y$。任给 $epsilon>0$，令 $eta=min(1/200,epsilon/7)$、$t=-1/2+6eta$，则 $-1<=t<=0$，且 $floor(y)^t<=2y^t$。所以 $R_(Q)(y)<=(2(64phi(Q)+3)+26)y^t$。用 $y^eta$ 吸收常数，得到第 1 节所需的 $R_(Q)(y)<=y^(-1/2+epsilon)$。

#tag[闭合证明]　取第 4 节选定的 $d$，第 3 节便排除 $Reop rho>1/2$ 的非平凡零点。完备函数
$ xi(s)=frac(1,2) s(s-1)pi^(-s/2)Gamma(s/2)zeta(s) = xi(1-s) $
把临界带左半边的零点反射到右半边。因此所有非平凡零点均在 $Reop s=1/2$ 上。对模 $N$ 的狄利克雷特征，取 $Q=18480N$ 并诱导到模 $Q$。所添 Euler 因子在 $Reop s>0$ 非零，原始特征的函数方程把 $chi$ 的零点与共轭特征的零点配对，给出同一结论。对 $zeta$，带外的零点只有负偶数，$zeta(0)=-1/2$，$s=1$ 为极点。

#refs[Lean 对照　#src("New/Reduction/OneSidedBound", 74)[尺度选择]　·　#src("New/Reduction/OneSidedBound", 200)[实数单边估计]　·　#src("New/Reduction/OneSidedBound", 239)[半平面非消失]　·　#src("New/Main", 47)[回到黎曼猜想]。]

#pagebreak()
= 附录　原文、形式证明与复核记录 <sources>

#tag[原证明与中文稿]　Levent Alpöge 于 2026 年 11 月 20 日公开与 Claude 合作完成的形式证明。Lean FRO 与 Mathlib Initiative 于 11 月 21 日确认，检查的定理陈述与 Mathlib 中的黎曼猜想一致，且证明通过多个内核。本文依据 11 月 25 日公开的可读版源码。Michael O. Rubinstein 的英文讲义 v1.5.7（11 月 29 日，49 页）给出了与这份源码对应的数学解释。本文中的文字推导与小例由中文编写者整理。#link(original)[原作者说明]　·　#link(official)[联合声明]　·　#link(outlinepdf)[英文讲义]。

#tag[原形式化的入口]　顶层定理的类型是 Mathlib 的 `RiemannHypothesis`。`New.grh` 的内容是每个狄利克雷 $L$ 函数在开半平面 $Reop s>1/2$ 中的非消失性，主特征的极点除外。`New.zeta_zeros_on_line` 从它导出 $zeta$ 的零点陈述。代码中的这两步分别对应正文的单边判据与函数方程。#src("Statements", 3)[精确陈述]　·　#src("New/Reduction/OneSidedBound", 239)[半平面定理的证明]　·　#src("Main", 5)[最终定理]。

#tag[本次本机核验]　随附可读版源码对应提交 `72fead10`，818 个文件逐一与 MIT 公布的 SHA-256 清单相符。证明导出和目标导出解压后的 SHA-256 也均与公开记录相同。用 Lean 4.35.0 发行版随附的 `con-ron` 检查完整证明导出，耗时约 160 秒。

#band[#text(size: 11pt)[`con-ron --verified --jobs=6 readable-solution.ndjson` #linebreak()
`con-ron: accepted 216571 declarations (--verified)`]]

另行读取两个导出中的五条顶层定理，各自的类型名称相符。证明导出只有 `propext`、`Classical.choice` 与 `Quot.sound` 三条显式公理。MIT 公开记录还包括从源码构建、比较目标命题与证明，以及 Lean 默认内核等多种检查器的结果。此次本地内核检查的对象是公开的 Lean 证明项，中文正文是对其中数学论证的精简表述。#link(mit)[MIT 核验档案与复现数据]　·　#link(mit + "readable-standalone-con-ron-compare.log")[五个命题的独立比对记录]。

#refs[源码按提交固定　#link(project + "/tree/" + sha + "/grh")[grh-lean 的可读版]　·　#link("https://github.com/leanprover/lean4/releases/tag/v4.35.0")[Lean 4.35.0 发行版]。]
