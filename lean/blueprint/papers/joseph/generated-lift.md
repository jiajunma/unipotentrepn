# The group algebra element of a generated column

[Counting v4 (3.19)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Group algebra step #871](https://github.com/jiajunma/unipotentrepn/issues/871) ·
[The subgroup formula](subgroup-lift.md) ·
[Equivariant section](generated-splitting.md)

## Lifting the section term by term

Use finite groups $H,G$, a homomorphism $\varphi:H\to G$ and
a bijection $e:C\times H\to G$ satisfying $e(c,h)=d_c\varphi(h)$
with $d_c=e(c,1)$. In particular $C$ is nonempty and
$|G|=|C||H|$. Write $A$ for a representation of $H$ on $U$ and $S$
for a representation of $G$ on $Z$. Take complex dimensions
$r=\dim U>0$ and $m=\dim Z$. Let $b:Z\to U$ be an intertwiner for
the restricted action and $T:U\to Z$ a linear map. Form the family
from the [normalized section](split-block.md),
$$
      B_c=\frac m{|C|r}\,b S(d_c^{-1})T .
$$
Use the algebra map $\varphi_*$ sending $[h]$ to $[\varphi(h)]$.
For any family of endomorphisms $B_c$ set
$$
       D_e(B)=\sum_{c\in C}[d_c]\,\varphi_*(\mathcal L_A(B_c)).
$$
Distributing both finite sums shows that $D_e(B)$ is the sum
over pairs $(c,h)$ of the terms
$$
       \frac r{|H|}\operatorname{tr}_U(A(h^{-1})B_c)[e(c,h)].
$$
For the specified family, move the normalization outside the trace
and use $A(h^{-1})b=b S(\varphi(h)^{-1})$. This gives the product
$S(\varphi(h)^{-1})S(d_c^{-1})=S(e(c,h)^{-1})$ in this order.
The scalar reduces to $m/|G|$ by the cardinality formula, since
$|C|,|H|,r$ are positive. Cyclicity of the trace for rectangular
maps now gives
$$
 \frac{m}{|G|}\operatorname{tr}_U(b S(e(c,h)^{-1})T)
  =\frac{m}{|G|}\operatorname{tr}_Z(S(e(c,h)^{-1})Tb).
$$
Sum first over $H$, then over $C$. Reindex the product by $e$.
The right side gives the coefficients of $\mathcal L_S(Tb)$,
so $D_e(B)=\mathcal L_S(Tb)$. In particular the result is unchanged
when representatives or even the indexing type are changed.
The argument includes $C$ a singleton, $H$ trivial and $Z$ zero.

## Acting on the whole ambient space

Suppose $A$ is simple and $P$ acts on a finite-dimensional complex
space $V$. Let $f:U\to V$ be a nonzero $H$-map of multiplicity one.
Take an equivariant retraction $q:V\to U$ with $qf=1$. Let $S$ be
simple, $i:Z\to V$ a $G$-map and $a:U\to Z$ an $H$-map with $ia=f$.
Set $b=qi$, so that $ba=1$.

Acting by $\varphi_*(\mathcal L_A(B_c))$ in $P$ gives the same
endomorphism as acting by $\mathcal L_A(B_c)$ on the restriction
of $P$. Check this on each group basis element, then distribute
over the finite sum. The subgroup formula therefore gives
$fB_cq$ on all of $V$. For any family $B$ and any $v\in V$,
$$
 P(D_e(B))v=\sum_c P(d_c) f B_c qv
     =i\left(\sum_c S(d_c)a B_c\right)qv.
$$
The last equality uses $f=ia$, equivariance of $i$ and linearity.
For the normalized family the middle sum is $T$ by the right inverse
of evaluation from [#870](https://github.com/jiajunma/unipotentrepn/issues/870).
Thus
$$
             P(\mathcal L_S(Tb))=iTq .
$$
Precomposing with $f$ recovers $iT$.

## On the generated constituent

Take $Z$ to be the actual span of the translates of $f(U)$ with
its restricted action $S$. Simplicity follows from the nonzero
multiplicity-one occurrence. Use the inclusion $i$ of this span.
The generated-span property gives the $H$-map $a$ with $ia=f$.
An equivariant retraction $q$ exists by the finite group splitting
theorem since $A$ is simple and $f\ne0$. All the preceding formulas
apply, with $i$ the actual inclusion and $b=qi$. In particular the
coefficient at every $g$ is
$m\,\operatorname{tr}_U(b S(g^{-1})T)/|G|$, and the resulting action
on $v$ is the ambient value of $T(qv)$. These formulas use the same
choice of retraction. They do not require a splitting of the full
induced representation or a choice of geometric coordinates.

When the rows of the retraction have the stated ambient realization, the [individual left spans](row-ideal.md) support the intrinsic column before taking the polynomial quotient.
