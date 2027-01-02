# The compact factor on every sheet

[JAMS 9.5](https://doi.org/10.1090/jams/1082) ·
[Induced sections](section-derivative.md) ·
[The flag model](../../../CombUnipotent/Analysis/OpenCellCompactIwasawaFlag.lean) ·
[Formal task](https://github.com/jiajunma/unipotentrepn/issues/689)

Use the existing flag data for a subgroup $Q$ of a group $G$, the
inclusion $i:K\hookrightarrow G$ of a subgroup, a map $p:G\to\Omega$
and a multiplier $\delta$. Thus $p(x)=p(y)$ exactly when $xy^{-1}\in Q$,
$p\circ i$ is onto, the multiplier is one on $K$ and
$\delta(ax)=\delta(a)\delta(x)$ for $a\in Q$. Keep the continuity
assumptions of the flag. Set $H=K\cap Q$. No connectedness assumption
on either subgroup is needed.

For J4 assume a subset $\Sigma\subset Q$ satisfies the following
conditions. Every $a\in Q$ is $s h$ with $s\in\Sigma$, $h\in H$.
If $s,t\in\Sigma$ and $s^{-1}t\in K$, then $s=t$. Conjugation by
$H$ preserves $\Sigma$. The geometric choice of the positive polar
factor and its smoothness must be supplied in the actual group.

The flag decomposition gives $x=a k$ with $a\in Q$, $k\in K$.
Write $a=s h$. This yields $x=s(hk)$ with $hk\in K$. If also
$x=t l$ then $s^{-1}t=(hk)l^{-1}\in K$. Therefore $s=t$ and
cancellation gives $hk=l$. Choose the factors $q(x),c(x)$ with
$q(x)\in\Sigma$ and $q(x)c(x)=x$. For $h\in H$ the product
$(h q(x)h^{-1})(hc(x))$ equals $hx$ and has first factor in
$\Sigma$, so uniqueness gives both identities of J5. Similarly
$q(xk)=q(x)$ and $c(xk)=c(x)k$ for every $k\in K$. The flag equations
give $p(c(x))=p(x)$ and $\delta(q(x))=\delta(x)$. The latter equality
uses the value one on the full compact subgroup.

For the first part of the compact change of variables put
$T_g(k)=c(kg)$. It satisfies $p(T_g(k))=p(kg)$ and
$T_g(hk)=hT_g(k)$ for $h\in H$. More generally any map
$T:K\to K$ with these two properties is bijective. Indeed, if
$T(u)=T(v)$ then $ug(vg)^{-1}=uv^{-1}\in Q$. Hence
$h=uv^{-1}\in H$. The equality $T(u)=hT(v)$ forces $h=1$, so
$u=v$. For any $y\in K$ choose $k\in K$ with $p(k)=p(yg^{-1})$.
The fibre relation is invariant under common right multiplication.
It follows that $p(T(k))=p(kg)=p(y)$. Then $h=yT(k)^{-1}\in H$
and $T(hk)=y$. This argument uses neither normality nor a formula for
the inverse of $T_g$.

In particular, any lifted action with this equivariance moves each
entire fibre bijectively. This is the algebraic input to the change
of measure. For the flags used by A-2.1 the [upper factor in J52–53
and the tangent calculation of J5](compact-factors.md) supply the
smooth slice and prove the Jacobian identity for every continuous
test. Use [J147](mp-projection.md) for the metaplectic sheet.
