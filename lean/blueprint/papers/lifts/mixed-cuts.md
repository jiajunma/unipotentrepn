# Two projections of a full mixed flag

[A-2.1](../THEOREM21.md) · [Full flag](mixed-operators.md) · [Two planes](../../src/chapters/written_planes.tex) · [Mixed bound](../../src/chapters/written_mixedbound.tex) · [#629](https://github.com/jiajunma/unipotentrepn/issues/629) · [#649](https://github.com/jiajunma/unipotentrepn/issues/649) · [#650](https://github.com/jiajunma/unipotentrepn/issues/650) · [#802](https://github.com/jiajunma/unipotentrepn/issues/802) · [#707](https://github.com/jiajunma/unipotentrepn/issues/707)

## I118. The two projections and the two numbers

Take the full flags and pair $M$ of [I110–115](mixed-operators.md)
in one of the six isometry rows, with at least two
bad pairs, now in order $k_1\ge\cdots\ge k_s>0$.
Write $n_a$ for the multiplicity of $a$ in this
half list. As in (MF1) let $h$ be the number of
good residual pairs, zero for impossible dimensions.
Set $b=\prod_{a:n_a>0}(n_a+1)$ for a symmetric
$B(L-,-)$, and $b=1$ for an alternating one.
The full orthogonal groups and the actual sector
remain in force.

A prefix through $j$ has its own residual algebra,
the greatest stable quotient with the remaining
pairs and the good rows. This includes the empty
prefix and the whole flag. A merged flag keeps
the other cuts and forgets just the cut between
$j$ and $j+1$, replacing the two scalar blocks
by the greatest linear quotient at
$\rho_{k_j}\amalg\rho_{k_{j+1}}$. Use the simple
lift of I114 at the fine flag. For the line test
the fine flag can itself be a prefix through $j$,
projecting onto the prefix through $j-1$.

## I119. Nonzero relative sections

For both changes [FR2](../ac/flag-refinement.md)
applies with I111–112 on the omitted flag, including
the decreasing two-block linear flag. Thus the
operator just on the coarse flag uses the actual
quotient in I118. Its global word image is unchanged
since the map on the last factor is injective into
the family of fibre operators. In particular the
coarse comparison of graded local rings is on **the
same** top as before. In the prefix case each
remaining matrix there has its prescribed exact
shape by successive insertion. In the merged case
a square-zero matrix on the sum block of sizes
$p\ge r$ lifts by any $p$-space between its image
and its kernel. A strict rank drop below $r$
would give multiple choices at a top flag, which
is impossible by I111. At rank $r$ the kernel
recovers that space regularly. These arguments
verify both top comparisons for I113–114.
By FR3 the dense position orbit projects onto
the dense coarse orbit. In the balanced tensor
in FR3 the use of FL3 is between two **chart**
algebras. Both graded rings are Noetherian and
the isomorphism on the indicated local rings
comes from the very same ambient symbols. This
is all the strict presentation proof requires.

Apply FR4 to the original generating sections.
Here are details about finiteness at the fibre
which also justify the use of FR4 with a nonsplit
stabilizer. Restrict to the base open obtained by
deleting the smaller orbits of the position support.
The projected orbit is closed there. First take
the normal kernel, then a fibre, as in
[I59–60](arrow-charts.md). To transport a kernel
with additional flag coordinates, use the
isomorphism over the product with the acting group
before specializing. It carries the whole relative
flag and its operators by (FR1). It identifies
the normal kernel with the family transported from
one fibre module $\mathcal T$. Submodules compatible
with the stabilizer and the fibre operators give
submodules on the orbit. The derivative along an
orbit direction is solved from the infinitesimal
group action by subtracting the relative operators,
outer scalar and normal correction. The free normal
derivatives then extend these submodules and one
contracts to the original charts. It follows that
$\mathcal T$ is equivariantly simple. This argument
works for submodules of compatible fractions, with
no finiteness needed at specialization.

For completeness pick one nonzero local section
of $\mathcal T$ and extend it after a projective
twist by clearing denominators as in I113. The
section at the initial chart is unchanged in its
local trivialization. The Plücker line shifts
are linearized for the stabilizer. Its span in the
twisted sections is finite by the algebraic action
and the finite kernel diagram, also for an infinite
coefficient space. Untwist and generate by this
span. The result is a nonzero coherent equivariant
submodule, hence everything. It has compatible
good filtrations by applying the orders to these
finite local generators. Now I113 gives finiteness
of the sections over the residual word algebra
with the untouched factor. For that factor use
the product of the incidence with its affine
symbol scheme. The projection remains projective.

Nonvanishing is separate. Choose a generating
section that survives over a base product chart.
Multiplying by a maximal surviving monomial of
the base normal equations takes it into the
normal kernel on the **whole** relative flag,
since a finite cover bounds its normal order.
After transport and faithful base extension this
still yields a nonzero section. The finite kernel
diagram tensors over the field with the base
functions. Thus
$\Gamma(X_0,\mathcal T)\ne0$. Divide out the
base normal determinant. The differential on
this space is as in FR4, with the remaining
scalar trace of each outer block. At the final
dense orbit the two normal determinants multiply
by the tangent exact sequence. The orbit tangent
projects onto the base orbit tangent by transport,
with kernel the vertical orbit tangent.

## I120. A word bound for relative sections

Let $D$ be any of the residual or linear image
algebras just obtained, $d'$ the dimension of
its symbol top and $Z$ any nonzero finitely
generated left module over it. Then
$$
                      2\dim S(Z)\ge d'
$$
for its good symbol support $S(Z)$. In particular
the argument does not require an admissible compact
action. To make this explicit take a finite
generating space and its word filtration $Z_j$.
Choose finitely many spanning Lie letters with
nilpotent adjoint, allowing central letters.
Use the root letters and the conjugates of the
negative simple root letters as in
[I40](packet-growth.md), so the coroot directions
are spanned as well. On words of length at most
$j$ each of these adjoints has power $qj+1$ zero
for one fixed $q$ by Leibniz. Put $c$ equal to
$q$ times the number of letters. Ordered products
of their adjoints through length $cj$ span all
products on this word space, by sorting with
shorter bracket terms. A word combination of
order at most $j$ killing $Z_{cj}$ therefore has
all iterated commutators killing $Z_0$. Moving
it past any word proves it kills $Z$. Hence
the word image on $Z$ through level $j$ embeds
in $\operatorname{Hom}(Z_{cj},Z_{(c+1)j})$.

For $a=\dim S(Z)$ this space has dimension
$O((j+1)^{2a})$ by polynomial module growth.
The lower bound on the image is $c'(j+1)^{d'}$
with $c'>0$. Indeed its kernel upstairs is a
proper two-sided ideal over the central evaluation.
Intersect the finite list of full-group translates,
which is finite by infinitesimal adjoint stability
on each word space. The intersection is in the
greatest stable ideal. Compare the diagonal map
and lift independent symbol coordinates as in I39.
This proves the estimate, including $d'=0$.
Equivalently here the intersection is already
the prescribed ideal, since each annihilator
contains that ideal. The same proof works for
any nonzero subquotient by filtered Noetherianity.

## I121. A prefix with remaining bad heights

Project the simple lift through $j$ to the prefix
through $j-1$. Take the relative simple of I119.
On the base orbit use [FO1](../ac/flag-orbits.md)
for that prefix, with no claim of FO3 there.
In its residual space $V_{\rm rel}$ the image $W$
of $LR$ is an isotropic space, and
$Z=W^\perp/W$ has the remaining compact symmetry.
Here $R$ is the radical at the prefix and $L$
acts on representatives in the original space.
Refine the induced flag of $W$ to a complete one.

After normal division the following operators on
the relative sections act locally finitely together,
up to the linear scalar in FO2.

* Take the radical at $W$. In the splitting of FO1
  the maps to $W$ with their negative adjoints and
  the allowed corners lift by adding their
  $L$-translates, which vanish on the quotient.
* Take the upper triangular letters on $W$. Lift by
  the matched letters on the filtered complement
  of $U$ in $R$, and the inverse dual action.
* Use the compact symmetry on $Z$ extended by the
  identity on the paired spaces.

These are stabilizer actions on the relative
sections by I119. Subtracting scalar shifts
preserves each finite span. The trace on the
residual letters is taken with the original
bilinear form. Choose a finite generating span
stable under these actions. Their symbols kill
the associated graded, by moving each letter
through words. Thus the symbol lies in the
perpendicular of this Lie algebra. On the
other hand the word image gives the mixed
orbit bound by I111–112. The half-dimension
inequality [PH1–2](../ac/triangular-detection.md)
on each nilpotent orbit and I120 force a point
on the mixed top. Indeed missing it would give
strictly less than half the required dimension
on each of finitely many orbits. The argument
is valid for every good filtration by OQ4.

By I113 the symbol of the relative module on
the $k_j$-plane variety meets that top too.
Here one uses just the leading-term injection,
since the section module is known to be nonzero.
If an excess line occurs in the first nonzero
jump of the filtered $W$, the full line radical
is available. It is generated by the matched
strict triangular letters into that line, the
maps from $Z$ to the line with their negative
adjoints and the corners with one leg there.
All these lift with zero outer traces and,
in the metaplectic case, root one. Their
exponentials generate a unitriangular lift in
a basis ordered by the two flags, and the kernel
has trivial differential after normal division.
Indeed any product of positive line-weight
letters still has positive weight, using the
lifted line torus of FO3. Thus the kernel is
unipotent and acts trivially by exponential
coordinates. The line radical acts on the
module with the unshifted operators of FL1.
This verifies the action required in (P1).

## I122. Ordinary summands with the same invariant tests

Here is the component argument in (P2) and
(P3–5) in the precise form we use. Suppose
$\mathcal T$ is coherent and equivariantly simple,
the operators have Noetherian graded chart algebras
and the acting algebraic group $H$ has differential
in the operators, possibly plus scalars. Use an
invariant quasi-affine open in a matrix space or
a projective flag with linearized projective shifts.
Then $\mathcal T$ is a finite sum of ordinary
simples. The same conclusion holds for a finite
algebraic cover with its actual action.

Choose a maximal ordinary submodule by the ascending
chain condition. It is stable under $H^\circ$.
Indeed on a projective flag generate it as in I119
by finitely many twisted sections, using **only**
extension by clearing denominators on a finite
cover for this step. On the matrix open use ambient
principal opens and multiply by powers of their
defining functions to get global generators.
In detail such a power clears the local denominators
on all other members of the cover. Increasing the
power together kills the finitely many overlap
differences. On the initial chart this only multiplies
the chosen generator by a unit. The subspace of
sections lying in the submodule is Lie stable, since
the differential comes from operators and the twist
contributes only multiplication in each chart. All
global sections of the ambient module in use are
locally finite by the action isomorphism and finite
kernel diagram. On a finite rational span Lie
stability implies stability under the identity
component by exponentiation. Undo the local twists.
This proves the claim on the submodule.

The intersection of the finitely many translates
is zero by equivariant simplicity. Thus $\mathcal T$
embeds into the finite sum of the translates of its
simple quotient. A submodule of such a sum is a sum
of simples. For example take a maximal sum of
coordinate summands disjoint from the submodule.
Every other coordinate summand maps into the
submodule modulo this sum by simplicity. This
gives a complement and the assertion by projection.
For any one simple submodule its translates
generate $\mathcal T$, and a finite subsum suffices.
All simple constituents therefore have the same
isomorphism-invariant tests which are unchanged by
the acting group, such as meeting a stable symbol
stratum, or the maximum of a transported matrix
rank. This last inference uses the full group,
even when a single component does not suffice.

## I123. Full rank on the two-block flag

Now merge $p=k_j$ and $r=k_{j+1}$ and put $n=p+r$,
$T$ the sum quotient. Use the ordered blocks of
[(P3)](../../src/chapters/written_planes.tex)
in $T$ and their reversed order on $T^*$. The
stabilizer has all the shears of that triangular
order. I119 gives its relative module with nonzero
sections. In this fixed coarse frame split off the
constant good pair as in (P3). To check explicitly
the normal convention, at the relative dense point
the normal line remaining after I119 is just the
vertical normal determinant. The group of the
untouched $Z$ acts trivially on all vertical
positions, so no determinant character on $Z$
remains. In $M$ take the product cover first.
The common sign is trivial on the tensor. The
interpolation on finite independent tuples in
the good pair is consequently made with the very
same Lie operators and compact action as in I115.
On every chart this splits off that pair. The
coefficient space in the other factor is obtained
by applying linear functionals to the good vectors,
so the splitting commutes with localization.
Taking global sections also retains this factor,
by the finite kernel diagram. Thus the scalar
relative problem is simple with the indicated
equivariance and its sections are nonzero.

Its symbol reaches rank $r$. Indeed for the sections
use the two-block word image in I119 and a finite
generating span stable under the triangular group
of (P3), allowing its given scalar shifts and covers.
Only Lie stability of the span is needed. This is
available by the stabilizer action on the sections
after splitting, since each Lie letter acts by
an operator plus its scalar. The symbols are
square-zero of rank at most $r$ and annihilate
the triangular Lie algebra. Over rank $t$ such a
matrix is given by its image $A$ and a surjection
$T/A\to A$, a cotangent vector at $A$ on the
Grassmannian. The pairing with an infinitesimal
change of $A$ is the trace pairing. Hence over
one orbit of dimension $e$ the perpendicular
locus has dimension at most
$$
                    e+t(n-t)-e=t(n-t).
$$
Indeed the orbit tangent equations are independent
up to rank $e$ by the transporters of (P3).
The group has finitely many such orbits, including
when the two-eigenspace block occurs. For $t<r$
we have $t(n-t)<r(n-r)$ since $r\le n/2$.
But the top has dimension $2r(n-r)$, by choosing
the image and then the surjection at rank $r$.
Apply I120 to the nonzero sections. This forces
rank $r$, also at $p=r$. By I113 the relative
symbol attains it as well.

## I124. What the adjacent rank tests give

Use the injection-frame calculation
[(P3–5)](../../src/chapters/written_planes.tex)
on the module of I123, **after** removing
the constant factor. In (P3) the merged index
$I_0$ represents $i,i+1$. An outside block has
one index $v$ outside that pair. In the common
part $U$ its first and second counts are
$u_{iv},u_{i+1,v}$ in increasing order of $v$.
In the nondegenerate part $C$ they are
$a_{iv},a_{i+1,v}$ in decreasing order of $v$.
For the central common block both counts are
$u_{i,i+1}$. It is a graph for the two-eigenspace
splitting and we assert no derivative bound
on that block alone. For the central form block
we use the bound only when the refinement there
is nondegenerate.

Here are two checks on the frame argument.

1. On a row group the exponent from the two slots
   is
   $h_i\operatorname{tr}_T-(n/2)\operatorname{tr}_{T/A}$
   where $A$ is the first space, by FO2 and
   $h_i-h_{i+1}=n/2$. On an outside factor
   include also the action on its matched slot.
   Thus after the quotient-frame twist the common
   powers on the outside linear groups are
   $h_i+h_v$ and $h_i-h_v$ respectively. They
   are integral. The square root on the two
   paired $U$ slots cancels by the dual blocks,
   and the two determinants on a paired $C$
   slot cancel. At the central symmetric block
   in $M$ remove the same total root as in FO4.
   The domain shift $n/2$ is integral even when
   the two heights tie. Thus the strong domain
   action in the rectangular test is ordinary,
   and the only possible extra derivative on a
   tested block comes from two different corrected
   determinant bits on a symmetric block.
2. On the injected frame the derivative rank
   is $r$ on the symbol since the square-zero
   matrix is, up to transpose and sign, $XY$
   with $X$ injective and $YX=0$. The affine
   extension of (P3–5) uses I122 on this open.
   For its Bernstein length argument one can
   also use lengths at the generic primes of
   dimension equal to the matrix dimension.
   With induced filtrations every nonzero
   subquotient reaches that dimension by the
   Weyl commutator bound there. Subquotient
   supports can only use the finitely many such
   components of the original support, and the
   local lengths are finite and additive by
   exactness. This gives the required ordinary
   simple submodule. Its restriction is nonzero
   because the extension is inside the direct
   image. All maximal derivative minors cannot
   act locally nilpotently there. Otherwise their
   powers on a cyclic generator would kill the
   corresponding symbols on the open. This
   justifies the full reverse test required by
   [RC2](../ac/derivative-columns.md).

Consequently at an outside block, with $x,y$
the sums of the first and second counts **before**
it in (P3), and $v'$ its second count, one has
$y+v'\le x$. This includes the empty cut by
the translation bound $d\le r-y$ for the
remaining derivative rank $d$ in (P4). At a
central nondegenerate form block one has
$y+v'\le x+\delta$, with $\delta=0$ in the
alternating case and $1$ in the symmetric case.
If the extra one is used, both blocks must be
present. For a fixed table and residual simple,
two assignments must have the same difference
of their two original bits. This uses the
ratio on each separate reflection in (P5).
The normal determinants in I119, the common
root and the frame shifts cancel in each ratio.

## I125. Eliminating long common slots

At $v<i$ in the common part apply I124 to get
$$
       \sum_{w\le v}u_{i+1,w}
                    \le \sum_{w<v}u_{iw}.
$$
For $v=1$ this eliminates the slots in column
one at rows at least three. If all earlier columns
are supported within one step of their diagonals,
the right hand side is zero whenever $v<i$.
Indeed $i-w\ge2$ for $w<v$. This proves the
same assertion on column $v$. Use symmetry and
the vanishing diagonal. Put $l_i=u_{i,i+1}$,
$l_0=l_s=0$. At the outside block $i+2$ the
first and second counts preceding it are
$l_{i-1}+l_i,l_i$ respectively and the
second count there is $l_{i+1}$. Thus
$l_{i+1}\le l_{i-1}$ for $1\le i\le s-2$.
In particular every even $l_i$ is zero.

This proves adjacency on $U$, including when
some of these positions are empty. It makes
**no** diagonality assertion on $C$. For that
one uses I121 on a different projection.
