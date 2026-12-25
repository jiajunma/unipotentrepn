# BMSZ 的实形式、Cartan 分解与 theta lifting 的符号

**结论。** 单个 classical space 的 Lemma 4.1 可以照用。对 Howe 对也保留原来的 $J_W,L_W$。固定 (4.10) 的双线性伴随、(6.3) 中不变的中心坐标和 §6.1 的 $e^{it}$ 后，Hom 空间上的辛形式应取 $d\,\mathrm{tr}(\phi^*\psi)$，其中 $d=\dot\epsilon$。真空的湮灭子空间应取 $L_W$ 的 $-i$ 特征空间。这两项分别由正定性和酉性决定。

这里核对的是 BMSZ 符号修正建议的线性代数、真空符号和图表标记。[BMSZ arXiv v7](https://arxiv.org/html/1712.05552v7) 的相关式号与建议稿相合。仓库的[论文 PDF](../papers/BMSZ_construction_unitarity.pdf) 是 v6，其 (4.9)–(4.12) 对应 v7 的 (4.10)–(4.13)。以下使用 v7 的编号，未逐页比对期刊排版，也未独立复证建议稿第 3 节涉及的全部表示论论证。

## 1. 实群由什么决定，如何选 Cartan 对合

令 $\alpha_1=1,\ \alpha_{-1}=i$。设 $V$ 是有限维复向量空间，$B$ 是非退化复双线性型。采用 [§4.1](https://arxiv.org/html/1712.05552v7#S4.SS1) 的约定，Hermitian 型对第一变量线性。

$$
\begin{gathered}
B(v,u)=\epsilon B(u,v),\qquad J^2=\epsilon d,\qquad L^2=d,\qquad LJ=JL,\\
B(Ju,Jv)=\overline{B(u,v)},\qquad B(Lu,Lv)=B(u,v),\\
h(u,v)=B(Lu,Jv),\qquad h>0.
\end{gathered}
$$

$J$ 反线性，$L$ 复线性。可以分两步处理这些条件。

**第一步，固定 $(V,B,J)$。** 令

$$
G_{\mathbb C}=\operatorname{Isom}_{\mathbb C}(B),\qquad
\sigma=\operatorname{Ad}J,\qquad G_0=G_{\mathbb C}^{\sigma}.
$$

$J^2$ 是实标量，故 $\sigma$ 总是反全纯对合。若 $J^2=1$，可在 $V^J$ 上讨论实双线性型。若 $J^2=-1$，则 $V^J=0$，此时 $J$ 给出四元数结构，实形式仍由群和李代数上的 $\sigma$ 取不动点得到。

从这三个数据就有一个通常不定的 Hermitian 型

$$
H(u,v)=\alpha_d B(u,Jv).
$$

事实上 $\overline{B(v,Ju)}=d B(u,Jv)$，且 $d\overline{\alpha_d}=\alpha_d$。由 $B$ 非退化，$G_0=G_{\mathbb C}\cap U(H)$。这里还没有选极大紧子群。

**第二步，选 $L$，等价地选一个相容分次。** 置

$$
 S=\alpha_d^{-1} L,\qquad V_\pm=\ker(S\mp 1).
$$

则

$$
 S^2=1,\quad JS=dSJ,\quad B(Su,Sv)=d B(u,v),\qquad h(u,v)=H(Su,v).
$$

$S$ 保持 $H$。两块 $H$ 正交，$H$ 在 $V_+$ 上正定，在 $V_-$ 上负定。因此 $(p,q)=(\dim_{\mathbb C}V_+,\dim_{\mathbb C}V_-)$ 就是 $H$ 的签名。$d=-1$ 时 $V_\pm$ 是原 $L$ 的 $\pm i$ 空间，$J$ 交换这两块，故 $p=q$。$d=1,\epsilon=-1$ 时 $J$ 在每一块上平方为 $-1$，故 $p,q$ 都是偶数。$S$ 在 $d=-1$ 时是 $B$ 的反等距，不能直接代回要求 $L$ 保 $B$ 的公式。

### 如何给已有的实形式选 $L$

任选正定 Hermitian 型 $h_0$，用 $h_0(u,v)+\overline{h_0(Ju,Jv)}$ 代替它，使 $J$ 反酉。写 $H(u,v)=h_0(Du,v)$，则 $D$ 可逆且自伴。由 $H(Ju,Jv)=d\overline{H(u,v)}$ 得 $DJ=dJD$。在 $D$ 的正、负谱空间分别取 $S=+1,-1$，便有

$$
 SJ=dJS,\qquad H(Su,v)=h_0(|D|u,v),\qquad L=\alpha_d S.
$$

因 $S$ 保 $H$，上式给出 $B(Su,Sv)=dB(u,v)$。所以 $L$ 保 $B$、与 $J$ 交换且满足正定性。这个构造对任意给定的 $(B,J)$ 都适用。

### 一组可直接验算的标准模型

令 $\kappa v=\bar v$，$B(u,v)=u^{\mathsf t}Fv$，记

$$
D_{p,q}=\operatorname{diag}(I_p,-I_q),\quad
R_n=\begin{pmatrix}0&I_n\\-I_n&0\end{pmatrix},\quad
Q=\operatorname{diag}(R_{p/2},R_{q/2}).
$$

表中 $D=D_{p,q}$，等维时用 $p=q=n$。$K_0$ 是线性实群 $G_0$ 的极大紧子群。

| 类型 | $(\epsilon,d)$ | $F$ | $J$ | $L$ | $G_0$ | $K_0$ |
|---|---|---|---|---|---|---|
| $B,D$ | $(+,+)$ | $D$ | $\kappa$ | $D$ | $\mathrm O(p,q)$ | $\mathrm O(p)\times\mathrm O(q)$ |
| $C,\widetilde C$ | $(-,-)$ | $R_n$ | $\kappa$ | $R_n$ | $\mathrm{Sp}_{2n}(\mathbb R)$ | $\mathrm U(n)$ |
| $C^*$ | $(-,+)$ | $DQ$ | $-Q\kappa$ | $D$ | $\mathrm{Sp}(p/2,q/2)$ | $\mathrm{Sp}(p/2)\times\mathrm{Sp}(q/2)$ |
| $D^*$ | $(+,-)$ | $I_{2n}$ | $R_n\kappa$ | $R_n$ | $\mathrm O^*(2n)$ | $\mathrm U(n)$ |

四行都是 $h(u,v)=u^{\mathsf t}\bar v$。$B,D$ 由 $p+q$ 的奇偶区分。这里按 [construction 的 (2.1)](https://arxiv.org/html/1712.05552v7#S2.SS1) 用全正交群，行列式扭转和稳定子的分支群要保留。$\widetilde C$ 在群层再取 metaplectic 双覆盖。

**同签名的唯一性。** 令 $T=L^{-1}J$，则 $h(u,v)=B(u,Tv)$，$T$ 反酉，$T^2=\epsilon$，$TL=LT$。可以从 $h,T,L$ 恢复 $B,J$。当 $d=1$，$T$ 保持两块，在每块按 $\epsilon=1,-1$ 取 $T$ 固定的正交归一基或四元数成对基。当 $d=-1$，在 $V_+$ 取任意酉基，并以其 $T$ 像为 $V_-$ 的基。这样得到同签名四元组间的同构。固定 $(B,J)$ 后，两种相容的 $L$ 因而由 $G_0$ 共轭。这个同构一般有许多选择。

## 2. 为什么这正是 Cartan 分解

用 $*$ 表示 $B$ 的双线性伴随，用 $\dagger$ 表示正定 $h$ 的 Hermitian 伴随。对 $V$ 上的复线性算子，

$$
A^\dagger=T^{-1}A^*T,\qquad
\theta=\operatorname{Ad}L=\operatorname{Ad}S,\qquad
\sigma\theta=\theta\sigma=\operatorname{Ad}T.
$$

$T^2=\epsilon$ 是标量。在 $G_{\mathbb C}$ 内 $g^*=g^{-1}$，在 $\mathfrak g=\operatorname{Lie}(G_{\mathbb C})$ 内 $X^*=-X$。从而

$$
(\sigma\theta)(g)=(g^\dagger)^{-1},\qquad
(\sigma\theta)(X)=-X^\dagger.
$$

这是紧实形式的共轭。**限制到实点后** 才能写 $\theta(g)=(g^\dagger)^{-1}$、$\theta(X)=-X^\dagger$。特别地 $K_0=G_0^\theta=G_0\cap U(h)$。

**为什么只看 Cartan 对合查不出符号错误？** $\operatorname{Ad}(-L)=\operatorname{Ad}(L)$，但固定 $B,J$ 后单独反转 $L$ 会把 $h$ 变成负定型。若像 (6.1) 那样同时把 $B,L$ 变成 $-B,-L$，正定型与 Cartan 对合都不变，带标签的正负特征空间却会互换。Hom 上的极化和行列式角色需要知道具体是哪一个特征空间。

### 复化与实李代数

$$
\begin{aligned}
\mathfrak g&=\{X:X^*=-X\}=\mathfrak k\oplus\mathfrak p,\\
\mathfrak k&=\{X\in\mathfrak g:SX=XS\},\qquad
\mathfrak p=\{X\in\mathfrak g:SX=-XS\},\\
\mathfrak g_0&=\mathfrak g^\sigma=\mathfrak k_0\oplus\mathfrak p_0,\qquad
\mathfrak k_0=\mathfrak k^\sigma,\quad\mathfrak p_0=\mathfrak p^\sigma.
\end{aligned}
$$

投影为 $(1\pm\theta)/2$，括号的分次由 $\theta$ 保括号得到。$\mathfrak k_0$ 是实点中的反自伴部分，$\mathfrak p_0$ 是实点中的自伴部分。$\theta$ 保持 $\mathrm{tr}(XY)$，故两块正交。又 $\mathfrak g$ 对 $\dagger$ 封闭，非零 $X$ 满足 $\mathrm{tr}(XX^\dagger)>0$，故 trace 配对非退化。这就证明了 [§4.1](https://arxiv.org/html/1712.05552v7#S4.SS1) 中 $\mathfrak p=\mathfrak k^\perp$，并解释了 $\mathfrak p^*\simeq\mathfrak p$。实点上 $-\mathrm{tr}(X\theta X)>0$ 对一切非零 $X$ 成立。

**几何上要区分两个空间。** $\mathfrak p_0$ 中的矩阵自伴，幂零元只有零。§9 的非零幂零轨道在复空间 $\mathfrak p$ 中取 $K_{\mathbb C}$ 轨道。若把 (4.13) 的值域写成 $\mathfrak p_0$，秩一例子就已不成立。再将这些复轨道与 $i\mathfrak g_0$ 中的实群轨道联系起来，需要另用 Kostant–Sekiguchi 对应。

令 $U=V_+$、$Z=V_-$。下表给出线性模型 $K_{0,\mathbb C}=G_{\mathbb C}^\theta$ 和它的复表示 $\mathfrak p$。

| 类型 | $K_{0,\mathbb C}$ | $\mathfrak p$ |
|---|---|---|
| $B,D$ | $\mathrm O(U)\times\mathrm O(Z)$ | $U\otimes Z$ |
| $C^*$ | $\mathrm{Sp}(U)\times\mathrm{Sp}(Z)$ | $U\otimes Z$ |
| $C,\widetilde C$ | $\mathrm{GL}(U)$ | $\operatorname{Sym}^2 U\oplus\operatorname{Sym}^2 U^*$ |
| $D^*$ | $\mathrm{GL}(U)$ | $\bigwedge^2 U\oplus\bigwedge^2 U^*$ |

$d=1$ 时两块 $B$ 正交且非退化，非对角块之一决定另一块。$d=-1$ 时两块全迷向，由 $B$ 配成对偶，$Z\simeq U^*$，两非对角块分别满足对称或反对称条件。$\widetilde C$ 的实际 $K_{\mathbb C}$ 是 $\{(a,z):a\in\mathrm{GL}(U),\ z^2=\det a\}$，在 $\mathfrak p$ 上的作用经由线性群，genuine 角色则需要保留 $z$。

### 实群的全局分解

[§6.2](https://arxiv.org/html/1712.05552v7#S6.SS2) 用的是 $G_0=K_0\exp\mathfrak p_0$。对 $g\in G_0$，令

$$
 A=g^\dagger g,\qquad X=\tfrac12\log A,\qquad k=g\exp(-X).
$$

$A=\theta(g)^{-1}g\in G_0$ 为正定自伴算子。每个特征值 $\lambda$ 是正实数，所以 $J$ 保持其特征空间。若 $u,v$ 的特征值分别为 $\lambda,\mu$，则 $B(u,v)=\lambda\mu B(u,v)$。故只有 $\lambda\mu=1$ 时配对才可能非零，此时 $\log\lambda+\log\mu=0$。这直接证明 $XJ=JX$ 和 $X^*=-X$。又 $X^\dagger=X$，所以 $X\in\mathfrak p_0$，$k^\dagger k=1$，即 $k\in K_0$。

由 $g^\dagger g=\exp(2X)$ 和正定矩阵的自伴对数唯一性，分解唯一。$K_0$ 是酉群的闭子群，因而紧。任何包含 $K_0$ 与 $g$ 的紧子群必包含全部 $\exp(mX)$，$m\in\mathbb Z$。有界性迫使 $X=0$，故 $K_0$ 极大紧。论证也适用于非连通的 $\mathrm O(p,q)$。在双覆盖上先分解投影，再沿指数提升，覆盖核已包含在 $K_0$ 的全逆像 $K$ 中。

## 3. Hom 空间上两个独立的符号

以下 $s$ 是 theta lift 的目标，$s'$ 是源，按 [§4.2](https://arxiv.org/html/1712.05552v7#S4.SS2) 写 $W=\operatorname{Hom}_{\mathbb C}(V,V')$，$\epsilon'=-\epsilon,\ d'=-d$。注意 Hom 箭头与提升箭头相反。保留

$$
 B'(\phi u,v')=B(u,\phi^*v'),\qquad
 J_W\phi=J'\phi J^{-1},\qquad L_W\phi=dL'\phi L^{-1}.
$$

$J_W^2=1,\ L_W^2=-1,\ J_W L_W=L_W J_W$，所以 $W^{J_W}$ 总是实空间。$\phi^*$ 对 $\phi$ 复线性，由两边型的对称性相反得 $(\phi^*)^*=-\phi$。

### 正定性决定辛形式

记 $\Omega_0(\phi,\psi)=\operatorname{tr}(\phi^*\psi)$。由 $T=L^{-1}J$ 和 $T'=(L')^{-1}J'$ 得 $\phi^\dagger=T^{-1}\phi^*T'$。再用 $L_W$ 保 $\Omega_0$，有

$$
\begin{aligned}
\Omega_0(L_W\phi,J_W\psi)
 &= d\,\operatorname{tr}(\phi^*T'\psi T^{-1})\\
 &= d\,\overline{\operatorname{tr}(\phi^\dagger\psi)}
  = d\,\operatorname{tr}(\psi^\dagger\phi).
\end{aligned}
$$

第二步的复共轭来自反线性 $T$。当 $d=-1$ 且 $W\ne0$，原式给出负定型。故取

$$
\boxed{\ \Omega(\phi,\psi)=d\,\operatorname{tr}(\phi^*\psi)\ },\qquad
\Omega(L_W\phi,J_W\psi)=\operatorname{tr}(\psi^\dagger\phi).
$$

还有一个独立检验。[§6.1 的 (6.3)](https://arxiv.org/html/1712.05552v7#S6.SS1) 交换两侧并把 $(B',J',L')$ 换成 $(-B',J',-L')$。在此识别下映射即 $\phi\mapsto\phi^*$，反向伴随变为 $\phi$。反向裸 trace 为 $\mathrm{tr}(\phi\psi^*)=-\mathrm{tr}(\phi^*\psi)$。恰好反向的 $d$ 也变号，所以修正后 (6.3) 才能保持中心坐标 $t$。只删 $L_W$ 中的 $d$ 虽能修复正定性，仍不能使裸 trace 在 (6.3) 下不变。

### 酉性决定极化

采用 §6.1 的 Heisenberg 群乘法，中心项为 $t+t'+\Omega(u,v)$，中心特征为 $e^{it}$。取非零 $u\in W^{J_W}$，令 $x=u-iL_Wu$，则 $L_Wx=ix$。置 $A=\mathrm d\omega(x)$，在共同光滑向量上有

$$
 \mathrm d\omega(J_Wx)=-A^\dagger,\qquad
 [A,-A^\dagger]=2i\Omega(x,J_Wx)\operatorname{id}
 =4\Omega(L_Wu,u)\operatorname{id}>0.
$$

若 $Av=0$，取内积得到 $-\|A^\dagger v\|^2=4\Omega(L_Wu,u)\|v\|^2$，故 $v=0$。$+i$ 空间不能湮灭真空。标准 Fock 模型的湮灭和生成空间依次为

$$
 \boxed{\mathcal X=\ker(L_W+i),\qquad \mathcal Y=\ker(L_W-i)}.
$$

当 $W\ne 0$ 时，原公式在 $d=1$ 时正定，但 $+i$ 空间与真空条件冲突。在 $d=-1$ 时原来的负号会对调生成与湮灭，仍违反 Lemma 4.1。若要保留裸 trace 作坐标，修正后的中心特征应写为 $e^{idt}$。同时固定裸 trace 和 $e^{it}$ 会使某些具体提升发生变化。

## 4. 一个同时解释极化和下降的分次

由于 $\alpha_d\alpha_{-d}=i$，用 $S=\alpha_d^{-1}L,\ S'=\alpha_{-d}^{-1}L'$ 写原来的 $L_W$ 可得

$$
 L_W\phi=iS'\phi S,\qquad
 \boxed{\phi\in\mathcal X\iff S'\phi=-\phi S\iff S\phi^*=\phi^*S'}.
$$

最后一步用 $S^*=dS$ 与 $(S')^*=-dS'$。因此 **$\phi$ 交换正负块，$\phi^*$ 保持正负块**。换回原记号即修正后的 (4.12)，

$$
 \phi L=i d L'\phi,\qquad L\phi^*=-i d\phi^* L'.
$$

两个复合 $e=\phi^*\phi$ 和 $e'=\phi\phi^*$ 都交换正负块，且由 $(\phi^*)^*=-\phi$ 知都是双线性型的反自伴算子。故 $e\in\mathfrak p,\ e'\in\mathfrak p'$，(4.13) 的代数映射可以保留。**只验这一点并不能决定符号**，因为在 $\mathcal Y$ 上 $\phi$ 保分次、$\phi^*$ 反转分次，两个复合仍在对应的 $\mathfrak p$ 中。

另有两个直接推论。Lemma 4.3 的 $\phi^*$ 把 $L'$ 的 $\lambda$ 空间送到 $L$ 的 $-id\lambda$ 空间。Lemma 8.21 中应取 $b\mapsto i L_W b$，它在 $\mathcal X$ 上为 $+1$。

### 直接从 Jordan 链的核端读 signed diagram

对幂零 $e\in\mathfrak p$，用

$$
 P_j(e)=\frac{\ker e\cap\operatorname{im}e^{j-1}}
                   {\ker e\cap\operatorname{im}e^j},\qquad j\ge 1.
$$

每条恰好长 $j$ 的链在此贡献一个核端向量。因 $Se=-eS$，分子分母都分次。按 [§9.1–9.2](https://arxiv.org/html/1712.05552v7#S9.SS1) 的 $\mathring X$ 与 $\mathrm{St}_j$ 约定，有

$$
 \mathscr O(j)=(\dim P_j(e)_+,\dim P_j(e)_-).
$$

核对这一点时要跟踪一个相位。令 $t=(-1)^{j-1}$。$\ker\mathring X$ 在标准二维表示上由 $(1,i)^{\mathsf t}$ 张成，它是 $R_1$ 的 $i$ 特征向量。在 $\mathrm{St}_j$ 上，核端的 $L_{\mathrm{St}_j}$ 特征值为 $(-1)^{\lfloor(j-1)/2\rfloor}i^{j-1}=\alpha_t$。重数空间的 $L$ 平方是 $dt$。因此 $P_j(e)$ 上的 $S$ 等于重数空间的分次算子乘以 $\alpha_t\alpha_{dt}/\alpha_d$。该因子只在 $d=1$ 且 $j$ 偶时为 $-1$，这时 $dt=-1$，两块等维，故分次维数仍与原文一致。

### 为什么 (9.13) 保持两栏次序

假设 $\operatorname{im}\phi$ 非退化。由正交分解和 $\ker\phi=\ker e$ 得

$$
 V'=\operatorname{im}\phi\oplus\ker\phi^*,\qquad
 \phi^*:\operatorname{im}\phi\xrightarrow{\sim}\operatorname{im}e.
$$

这个同构保持分次，并由 $\phi^*e'=e\phi^*$ 交织幂零算子。于是

$$
 P_j(e'|_{\operatorname{im}\phi})
 \simeq P_j(e|_{\operatorname{im}e})=P_{j+1}(e).
$$

最后一个等号直接来自商空间定义。$\ker\phi^*$ 上 $e'=0$，只增加长度为 $1$ 的块。这正给出 (9.13) 与 Lemma 9.2 的下降。若误用另一极化，上面的同构就会交换两栏。

反过来，在 $V/\ker e$ 上取 $B_Q([u],[v])=B(u,ev)$ 与 $S_Q[u]=[-Su]$。前者非退化且为 $-\epsilon$ 对称，后者对 $B_Q$ 的乘子是 $-d$，映射 $[u]\mapsto eu$ 保分次地同构到 $\operatorname{im}e$。因此该商的分次维数就是 naive descent 的签名。能否分次等距嵌入 $V'$，恰由 (9.14) 的两项余量非负决定。若 $d'=1$，逐块嵌入相同类型的复非退化双线性空间即可。若 $d'=-1$，选一侧基和另一侧对偶基即可。嵌入复合商映射所得 $\phi$ 满足 $\phi^*\phi=e$ 且属于 $\mathcal X$。这里是复几何问题，无须要求 $\phi$ 交织 $J,J'$。

**另一个独立的小问题。** v7 §9.1 在 (9.1) 后说前三条已推出 Hermitian 性。若只假设复双线性型的 $\mathfrak{sl}_2$ 不变性，仍可乘任意复标量。取 $j=1$，$B(u,v)=iuv,\ J=\kappa,\ L=1$ 就是反例。可补 $B(Ju,Jv)=\overline{B(u,v)}$，也可直接保留第四条的正定归一化。具体令 $m=j-1$，取 $B_2(u,v)=u^{\mathsf t}R_1v$，在对称张量上限制 $(-1)^{\lfloor m/2\rfloor} B_2^{\otimes m}$。这个符号与 $L_{\mathrm{St}_j}$ 的符号相消，直接得到正定型。此处无须改 $J_{\mathrm{St}_j},L_{\mathrm{St}_j}$。

## 5. 从真空角色到 marked diagram

由分次公式，

$$
 \mathcal X=\operatorname{Hom}(V_+,V'_-)\oplus\operatorname{Hom}(V_-,V'_+).
$$

作用是 $(g,g')\phi=g'\phi g^{-1}$。在 $d=-1$ 的一侧 $\det_{-i}=\det_i^{-1}$。用 [Lemma 8.23 中的李代数角色等式](https://arxiv.org/html/1712.05552v7#S8.SS8) $\zeta^2=(\det\mathcal X)^{-1}$，得到下表。非连通正交因子上的平凡角色仍是另行指定的归一化，不能由微分唯一决定。

| 带 $\mathrm{GL}$ 块的一侧 | 该侧的 $\det\mathcal X$ | 该侧的 $\zeta$ |
|---|---|---|
| $d=-1$，目标 $s$ | $\det_i^{\,p'-q'}$ | $\det_i^{-(p'-q')/2}$ |
| $d=1$，源 $s'$ | $\det_i^{\,q-p}$ | $\det_i^{(p-q)/2}$ |

半整数幂按 (4.7) 的 genuine 平方根理解。与 [§4.3](https://arxiv.org/html/1712.05552v7#S4.SS3) 相比，只反转目标侧非平凡指数。对普通 $C$ 型，标记上的 $\mathrm T^2=1$ 让指数正负等价。这里 $\mathrm T$ 指 (9.18) 的扭转，区别于第 1 节的反线性算子 $T$。在长度 $2j$ 的块上，$L_{\mathrm{St}_{2j}}$ 的两特征空间均为 $j$ 维，所以 $\det_i$ 在两个正交重数因子上的限制各为行列式的 $j$ 次幂。这恰在长度 $2\bmod 4$ 时翻转标记。若目标是 $\widetilde C$，按 [§9.3 的 (9.16)](https://arxiv.org/html/1712.05552v7#S9.SS3) 还要张量 $\det_i^{-1/2}$，故有效指数为 $-(p'-q'+1)/2$。所以 [§9.5 的 (9.32)](https://arxiv.org/html/1712.05552v7#S9.SS5) 的 $\widetilde C$ 项应取

$$
 \mathrm T^{(p'-q'+1)/2}\qquad\text{替换}\qquad
 \mathrm T^{(p'-q'-1)/2}.
$$

两者相差一次 $\mathrm T$。反向 (9.31) 已是 $+1$。这说明为何 signed diagram 的下降公式可以保留，而 marked diagram 的提升仍需调整。

## 6. 秩一检验能区分哪几个问题

取 $s=(\widetilde C,1,1),\ s'=(B,1,0)$，$F=L=R_1,\ F'=L'=1,\ J=J'=\kappa$。对行向量 $\phi=(a,b)$，

$$
 \phi^*=(-b,a)^{\mathsf t},\quad L_W\phi=(-b,a),\quad
 \Omega_0(L_W\phi,J_W\phi)=-(|a|^2+|b|^2).
$$

这在最小维数上已经否定了原来裸 trace 满足正定性的断言。采用修正后的 $-i$ 空间，取 $\phi=(1,i)$，有

$$
 e=\phi^*\phi=\begin{pmatrix}-i&1\\1&i\end{pmatrix}
     =-i\mathring X,\qquad e'=\phi\phi^*=0.
$$

$\ker e=V_i$ 是 $L$ 的 $+i$ 线，故 $\mathscr O(2)=(1,0)$。反选 $\phi=(1,-i)$ 则 $\ker e=V_{-i}$，给出 $(0,1)$。这两条线不能被与 $L$ 交换的 $K_{\mathbb C}$ 互换。两个幂零矩阵都落在 $\mathfrak p$，而只有前者与 (9.13) 及源签名 $(1,0)$ 相合。

在正确的轨道上，$\mathcal X$ 对 $\mathrm{GL}(V_i)$ 的权为 $+1$，真空权为 $-1/2$。取源的平凡角色，(9.16) 再减 $1/2$，所得权 $-1$ 在长度二重数空间的 $\mathrm O(1)$ 上非平凡。故 **轨道是 $(1,0)$，标记是 $(-1,0)$**。这与换到 $(0,1)$ 是两件不同的事。

## 7. 与 Lean 证明的对应

[实形式与极化蓝图](../lean/blueprint/src/chapters/forms.tex) 逐项链接到
[Classical](../lean/CombUnipotent/Classical) 下的证明。单个空间上的实
Cartan 分解由 real_decomposition 给出，Hom 上的正定性由 homB_pos 给出。
creation_action_kernel 假定酉伴随和 Heisenberg 交换子恒等式。
marked_lift_BM 假定真空角色的微分恒等式。这些假设明确保留在定理语句中。

[RankOne.lean](../lean/CombUnipotent/Classical/RankOne.lean) 计算矩映射和标记，
[Compute.lean](../lean/CombUnipotent/MYD/Compute.lean) 从涂色出发得到同样的秩一标记。
[Relabel.lean](../lean/CombUnipotent/MYD/Relabel.lean) 证明修订前后相容下降链
所得的两个周期通过逐项对合对应。详细编号、两个组合勘误及主定理的适用范围见
[两篇论文的勘误](../papers/BMSZ_combinatorial_corrections.md)。
