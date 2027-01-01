# Right characters on ambient double cells

[Counting v4, Definition 3.20](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23) ·
[Coset basis](coset-basis.md) · [Right multiplicities](support.md) ·
[Ambient right types](https://github.com/jiajunma/unipotentrepn/issues/866)

Keep the coset coordinates $e:C\times H\to G$ and group map
$\varphi$ of the [matrix calculation](coset-basis.md), with
arbitrary integral basis $d$ and translated basis $D$. Write $U_i$
for the right representation on the component of the double
cell at $i$ and $V_{c,i}$ for its ambient counterpart at $(c,i)$.

## Character and support

The component through $(c,i)$ consists of all $(a,j)$ with $j$
in the component of $i$. At $(1,h)$ the equation
$1^{-1}r_a=e(a,1)$ gives the original integral right matrix
on every copy. On the quotient, the diagonal at $(a,j)$ is
therefore the integral diagonal at $j$ for $j$ in the component
and zero otherwise. Sum first on the integral index, obtaining
$\chi_{U_i}(h)$ independently of $a$, and then on $a$. Thus
$$
 \chi_{V_{c,i}}(h)=|C|\chi_{U_i}(h).
$$
For any finite-dimensional complex representation $X$ of $H$,
multiply by $\chi_X(h^{-1})$ and take the mean over $h$.
The character formula for the intertwiner dimension and injectivity
of the cast from the natural numbers give
$$
 \dim\operatorname{Hom}_H(X,V_{c,i})
 =|C|\dim\operatorname{Hom}_H(X,U_i).
$$
The factor $|C|$ is positive because the preimage of the identity
under $e$ has a first coordinate. Consequently occurrence in
$V_{c,i}$ and in $U_i$ are equivalent. For simple $X$ the latter
set is a unique nonempty integral double cell. Taking all copies
gives exactly one ambient double cell with multiplicity
$|C|\dim X$ on every index and zero elsewhere.

## The relation on witnesses

Suppose $X,Y$ occur in the two ambient components at $(c,i)$
and $(a,j)$ with the first vertex reaching the second by
mixed paths. The occurrence criterion and the path projection
give the integral witnesses $i,j$. Conversely choose any
copy for the two integral witnesses, for example the one
containing the identity in the ambient group. The same
occurrences hold and the integral path lifts. These two
implications identify the relations for all test modules.

For irreducible tests the [principal-span criterion](principal.md)
reads this integral relation as reverse inclusion of actual spans.
In the signed regular basis of a finite integral Coxeter system
use the [sign reversal](constituents.md) in the integral group.
Apply the comparison once more to the sign twists in reversed
order to get the corresponding statement for the ambient
components. This argument does not use the ambient sign or
the stability of a special member. Identifying the coherent
model and the full product decomposition are additional steps.
