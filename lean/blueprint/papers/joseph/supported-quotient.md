# Restriction and the first quotient of the supported span

[Counting v4 (3.17)–(3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[The quotient map #874](https://github.com/jiajunma/unipotentrepn/issues/874) ·
[The supported lift](row-ideal.md) · [Common kernel](common-kernel.md)

## The ambient action of arbitrary supported elements

Let $G$ be finite, $S$ a simple finite-dimensional complex representation
on $Z$, $P$ a complex representation on $V$, and $i:Z\to V$ an injective
intertwiner. Write $A=\mathbf C G$. Suppose $q:V\to U$ is a linear
surjection with section $f:U\to V$. Use a linear left inverse $p:V\to Z$
of $i$, obtained by extending a basis of its image. We require neither
$p$ nor $f$ to intertwine $G$.

Let $c_j\in A$ for $j$ in a finite index set, and choose $v_j\in Z$ and
$\ell_j\in U^*$ such that for every $x\in V$
$$
             P(c_j)x=\ell_j(qx)i(v_j).
$$
Put $W=\sum_j I_{c_j}$, the sum of the original left spans. Define
the linear restriction $D:A\to\operatorname{Hom}(U,Z)$ by
$D(r)u=p(P(r)f(u))$. For $r\in W$ one has
$$
               P(r)x=i(D(r)(qx)). \tag{N13}
$$
For a single translate $[g]c_j$, applying the representation product
and then equivariance of $i$ gives $\ell_j(qx)i(S(g)v_j)$. Applying
this at $f(u)$ and using $qf=1$ and $pi=1$ yields
$D([g]c_j)u=\ell_j(u)S(g)v_j$. This proves (N13) for the translates.
For each $x$ the two evaluations in (N13) are linear in $r$. In
particular their agreement is preserved by zero, addition and scalar
multiplication. This gives (N13) on each individual span.

More generally let $Q$ be any predicate on $A$ true at zero and closed
under addition and scalar multiplication. It holds on all elements of
$W$ if and only if it holds on each $I_{c_j}$. Necessity follows from
the inclusion of each summand in the supremum. Conversely, form the
subspace $E=\{r:Q(r)\}$ using the three closure properties. The tests
on the summands give $I_{c_j}\subseteq E$ for all $j$, whence
$W\subseteq E$ by the least upper bound property. This includes the
empty family. Apply this criterion at fixed $x$ with agreement of the
two evaluations as $Q$ and use the individual span calculation. This
gives (N13) on the domain of the restricted linear map.
Alternatively the same computation uses a general multiplier in $A$
and the linear correspondence between intertwiners and module maps.

Any $T$ with $P(r)=iTq$ equals $D(r)$ by evaluating at $f(u)$ and
applying $p$. This proves uniqueness and independence of both choices
on $W$. The kernel of restriction on $W$ consists exactly of the elements
acting trivially on all of $V$, even in the presence of other copies of
$S$. The implication from $D(r)=0$ uses (N13) on all $x$.

## A section on the strict quotient

Suppose further that $v_j\ne0$ for each $j$ and $u_j\in U$ reconstruct
every $u=\sum_j\ell_j(u)u_j$. For $T:U\to Z$ put
$$
          L(T)=\mathcal L_S\bigl(Tqi\bigr).
$$
Linearity follows from linearity of composition and the matrix lift.
Apply the individual row theorem with $m_j=\ell_j q$. It gives
$L(T)\in W$ and $P(L(T))=iTq$ on the entire ambient module.
Hence $D(L(T))=T$. Restrict $D$ to $W$ and corestrict $L$ to $W$.

For any subspace $W_0$ of $W$ acting trivially on $V$, the preceding
kernel calculation gives $W_0\subseteq\ker(D|_W)$. The quotient universal
property gives a linear map $\bar D:W/W_0\to\operatorname{Hom}(U,Z)$
with $\bar D([r])=D(r)$. Its section $\bar L$ is $L$ followed by the
quotient projection. Indeed $\bar D\bar L(T)=D(L(T))=T$, giving
surjectivity and injectivity of the section. A class $[r]$ is in the
kernel precisely when $P(r)$ is zero on $V$. Every class has a
decomposition into $\bar L(\bar D([r]))$ and its difference from
that term. The latter is killed by $\bar D$, and applying $\bar D$
shows uniqueness of the two summands. Explicitly take the ordered
pair of the column and its residual class. For the reconstruction,
commute the sum to put the difference first and cancel the subtracted
class against the last summand. Equality of pairs follows from the two
coordinate identities. The assertion does not identify
$W_0$ with the entire kernel.

The calculation allows repeated rows. An empty reconstruction forces
$U=0$, and then the conclusions still hold with zero target and zero
section. No faithfulness hypothesis on either action occurs. The actual
basal row formulas, strict vanishing, the comparison with polynomial
evaluation and the two actions on the quotient remain part of
[#721](https://github.com/jiajunma/unipotentrepn/issues/721).

The [homogeneous power tests](power-column.md) detect the restricted column and identify the test kernel on any split quotient.
