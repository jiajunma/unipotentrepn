# The diagonal action on the real radical and its lift

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[The diagonal](levi-diagonal.md) · [The power lift](radical-power.md)

## L3. Real slices and the inverse diagonal

Use the same square matrices and levels as in the
[upper isometry calculation](matrix-radical.md). The real linear
maps $C$ and $s$ fix $1$, with $C$ multiplicative and $s$
antimultiplicative. Assume $s$ preserves the grades. A diagonal
$d$ has grade zero, $C(d)=d$ and $s(d)d=1$. Write $r=s(d)$.
Then $dr=1$ as well since the matrices are square over a field.

Apply $C$ to $rd=1$ to get $C(r)d=1$. Multiplying on the right
by $r$ gives $C(r)=r$. Apply $s$ to $dr=1$ to get $s(r)r=1$.
Multiplying on the right by $d$ gives $s(r)=d$. Thus $r$ satisfies
the diagonal equations, using grade preservation at zero. This
argument does not require $C$ and $s$ to commute on all matrices.

Write $D_{d,r}x=dxr$. This is a real linear map with inverse
$D_{r,d}$. Regrouping and cancelling $rd$ gives multiplicativity.
The map fixes the identity by $dr=1$. If $x$ has grade $j$ then
$dxr$ has grade $0+j+0=j$. For $C(x)=x$ and $s(x)=-x$ we have
$$
 C(dxr)=dxr,\qquad s(dxr)=s(r)s(x)s(d)=-dxr .
$$
Hence each real skew slice of a fixed grade is preserved.
Apply the same proof to $r$ to obtain the reverse inclusion.
No nonempty block or positive dimension is required.

## L4. The actual coordinate action

Let $X,Z$ be the full real skew slices in grades one and two,
respectively. Restrict the real linear map $D_{d,r}$ to both
subspaces and take their product $A$. The product of the
restrictions of $D_{r,d}$ is its inverse, by checking the two
matrix values. Thus $A$ is bijective on the actual coordinates.

Real linearity and multiplicativity show
$$
 D_{d,r}\big((xy-yx)/2\big)
       =\big((dxr)(dyr)-(dyr)(dxr)\big)/2 .
$$
Consequently $A$ respects the product with the half commutator in
the second coordinate. For the polynomial chart
$n(x,u)=1+(x+u+x^2/2)$ the same identities give
$$
                       d\,n(a)\,r=n(Aa).
$$
For a monoid homomorphism $\rho:\widetilde G\to M$ to the matrix
monoid and $g$ with $\rho(g)=d$, we have $\rho(g^{-1})d=1$.
Multiply by $r$ to identify $\rho(g^{-1})=r$.

Take a central identity fibre killed by the given exponent and
a choice of lifts along the chart. Apply the
[power conjugation identity](radical-power.md) to conclude
$gL(a)g^{-1}=L(Aa)$ for every $g$ over $d$. This statement uses
every component over the diagonal. The argument is algebraic and
requires no connectedness of the diagonal group. The projection,
continuity and multiplication statements for $L$ use the additional
hypotheses of the power construction.

The comparison with the free rectangular block, the real determinant
on each slice and the chart for the specified group and cover still
require separate proofs.

[The product chart](levi-homeomorphism.md) recovers the diagonal and radical factors continuously above the real parabolic.
