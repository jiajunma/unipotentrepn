# Equivariance and coordinates for the induced matrix block

[Counting v4 (3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[The splitting](split-block.md) ·
[Coset coordinates](coset-basis.md) ·
[The induced block](https://github.com/jiajunma/unipotentrepn/issues/870)

Use the same compatible coordinates $e:C\times H\to G$ and let
$d_c=e(c,1)$. Write the two components of $e^{-1}(g d_c)$ as
$u_g(c)$ and $b_g(c)$, so
$$
  g d_c=d_{u_g(c)}\varphi(b_g(c)).
$$
Compatibility implies $g e(c,t)=e(u_g(c),b_g(c)t)$ by the
[product formula](../../../CombUnipotent/CountingProof/HOneCosProduct.lean).
Apply this twice and use injectivity of $e$ to obtain
$$
 u_{gg'}(c)=u_g(u_{g'}(c)),\qquad
 b_{gg'}(c)=b_g(u_{g'}(c))b_{g'}(c).
$$
The factors for the identity are $c,1$ by the definition. Thus
$u_{g^{-1}}$ is a two-sided inverse to $u_g$ and
$b_{g^{-1}}(u_g(c))=b_g(c)^{-1}$. This also proves bijectivity and
the reindexing rule for any finite sum over $C$.

Take an $H$-representation $A$ on $U$. To act by $x=(g,h)$ on
a family $B$ of endomorphisms of $U$, form the following linear
map on families, written at the output index $a$.
$$
 (R_x B)_a=A(b_{g^{-1}}(a)^{-1}) B_{u_{g^{-1}}(a)} A(h^{-1}).
$$
This is linear by projection and composition. At $a=u_g(c)$ it reads
$A(b_g(c)) B_c A(h^{-1})$. The identity acts trivially since $A(1)=1$.
For $y=(g',h')$, evaluate $R_x(R_y B)$ at $u_{gg'}(c)$.
The left factors multiply to $A(b_{gg'}(c))$ and the right factors to
$A((hh')^{-1})$. The output index ranges over $C$, so this is exactly
$R_{xy}$. These formulas give the representation of $G\times H$.

As in the [linear splitting](split-block.md), take the two subgroup
intertwiners $a:U\to Z$ and $q:Z\to U$. Write $L_xT=S(g)TA(h^{-1})$.
For evaluation, the term of $E(R_xB)$ at index $u_g(c)$ is
$$
 S(d_{u_g(c)}) a A(b_g(c)) B_c A(h^{-1})
 = S(g)S(d_c)a B_c A(h^{-1}).
$$
Indeed commute $A(b_g(c))$ past $a$ and apply the product formula
for $g d_c$. Reindexing gives $E(R_xB)=L_x E(B)$.
For restriction, $d_{u_g(c)}^{-1}g=\varphi(b_g(c))d_c^{-1}$.
Evaluate $J_s(L_xT)$ in that component and move $S(\varphi(b_g(c)))$
past $q$ to obtain $A(b_g(c))J_s(T)_c A(h^{-1})$. This proves
$J_s(L_xT)=R_xJ_s(T)$ for every scalar $s$. In particular the
projection $J_sE$ commutes with both actions, and the kernel of $E$
is stable under the action.

Finally replace $d_c$ by $d'_c=d_c\varphi(t_c)$. In copy $c$
replace $B_c$ by $A(t_c^{-1})B_c$. This is invertible with inverse
left multiplication by $A(t_c)$. In the formula for $E$, the new
factor $S(\varphi(t_c))$ commutes past $a$ and cancels the inserted
operator. For $J_s$, use $(d'_c)^{-1}=\varphi(t_c^{-1})d_c^{-1}$
and commute the first factor past $q$. Thus the same coordinate
change gives the new section. No step requires $A$ to be self-dual.
