# Operators on the values of normalized sections

[Proposition A-9.5](https://doi.org/10.1090/jams/1082) ·
[Induction](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Compact picture](../ac/compact.md#c3-compact-finite-normalized-sections) ·
[Normalized operators](../../../CombUnipotent/LeviExtension/CompactModelOverlap.lean)

Let $S$ be the given normalized sections for the source $X$ and target
$Y$. Keep the full parabolic $Q$, including components and any central
kernel. Write $E(y)=f_y(1)$ for evaluation and $W=\operatorname{im}E$.
It is a subspace by linearity of realization and evaluation. For $g\in G$
one has $f_y(g)=E(Y(g)y)$ by right translation. Thus all section values
belong to $W$, including zero when $Y$ vanishes.

For $p\in Q$ set $a(p)=\sqrt{\delta(p)}$ and $N(p)=a(p)X(s(p))$ with
the specified representative $s(p)$. Covariance gives
$N(p)f_y(g)=f_y(pg)$ for every $g$. Hence $N(p)E(y)=E(Y(p)y)$ and
$N(p)$ preserves $W$. The same formula at the identity and at a product
gives $N(1)w=w$ and $N(pq)w=N(p)N(q)w$ for $w=E(y)$. Both inverse
identities follow by taking $q=p^{-1}$ or $p=q^{-1}$. The restricted
operators are bijective. Positivity makes each $a(p)$ nonzero.
The subspace is closed under multiplication by its inverse, so the
operators $X(s(p))$ also preserve $W$. Since $a(1)=1$, their identity
law follows at once. By linearity of $X(s(p))$, the factors on the
two sides of the multiplication law are $a(pq)$ and $a(p)a(q)$.
They agree by multiplicativity of the positive square root. Cancel
this nonzero scalar. Evaluation onto $X$ would therefore imply LeviLaw
on $X$. It is not required for the assertion on $W$.

A second argument gives LeviLaw on all of $X$ from actual descent.
Let $\pi:H\to L$ and $q:Q\to L$ be homomorphisms, with
$\pi(s(p))=q(p)$ and $\ker\pi$ acting trivially on $X$. If
$\pi(u)=\pi(v)$, then $v^{-1}u$ acts trivially. Apply $X(v)$ and use
$v(v^{-1}u)=u$ to conclude $X(u)x=X(v)x$ for every $x$. The two lifts
$s(1)$ and $1$ have the same image, as do $s(pr)$ and $s(p)s(r)$.
Applying the comparison in these two cases proves the desired identity
and multiplication laws. The argument works for any choice of lifts,
and uses the entire kernel. This supplies the operator law wherever
the quotient action has been established. Constructing the paper's
induction, proving the differential comparison and computing the weak
cycle with its multiplicities remain separate tasks.

The [comparison of derivatives](section-derivative.md) uses the
operator law at the identity, a local factorization and the
specified derivative limits.
