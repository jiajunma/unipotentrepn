# The same ordered lift for both upper bounds

[A-2.1](../THEOREM21.md) · [AQ1–4](../ac/quiver.md) · [UR1–6](../ac/ordered-chain.md) · [RO2](../ac/real-flags.md) · [#419](https://github.com/jiajunma/unipotentrepn/issues/419) · [#564](https://github.com/jiajunma/unipotentrepn/issues/564) · [#612](https://github.com/jiajunma/unipotentrepn/issues/612)

## I54. The ordered chain on an arbitrary competitor

Take either the real general linear row with matrix compact
complexification $K^m=\mathrm O(V_0)$ or a unitary row
with $V_0=P_+\oplus P_-$ and $K^m=\mathrm{GL}(P_+)\times
\mathrm{GL}(P_-)$. Write $K$ for the actual compact
complexification, including the determinant cover when
$\delta=1$ in unitary type. Put $N=\dim V_0$.

Let $c_1,\ldots,c_s$ be the positive dual rows in any
order decreasing weakly **within** each parity. We shall
group the two parities, good first for the unitary rows.
The orbit uses the sorted list. The central parameter
$\lambda=\coprod_i\rho_{c_i}$ is unchanged up to the Weyl
group. Start with any simple pair $M$ of the prescribed
sector killed by the greatest ideal at this character.

Use $n_i=\sum_{j>i}c_j$, $\dim V_i=n_i$, $V_s=0$,
$L=\prod_{0<i<s}\mathrm{GL}(V_i)$ and $G_0=\mathrm{GL}(V_0)$.
On
$$
 E=\bigoplus_{i=1}^s\operatorname{Hom}(V_i,V_{i-1})
$$
write $X_i$ for the position arrows and $Y_i$ for the
reverse derivative arrows under trace. A matrix change
takes $X_i$ to $h_{i-1}X_i h_i^{-1}$. Let $\mathcal W$
be the Weyl algebra with $[\partial_a,x_b]=\delta_{ab}$.
For the linear map $A$ induced on $E$ by a Lie letter
write
$$
       v(A)f(x)=df_x(-Ax),\qquad
       \mu(A)=v(A)-\tfrac12\operatorname{tr}_E A.
$$
Commutation on functions and derivatives gives the
usual differentiated action on $\mathcal W$.
Call an equivariant module strong when the group
differential is $v$, and keep the name original action
for the differential $\mu$ below. At $N=0$ use no arrows
and the one-dimensional module of the prescribed sector.

## I55. A left ideal and two successive quotients

Assume $N>0$. Form
$$
 Q=\mathcal W/\mathcal W\mu(\mathfrak l),\qquad D=Q^L .
$$
Use the **left** ideal. Invariants lift by unitary averaging
on finite word spaces, since a rational subspace fixed by
the compact group is fixed by the complex group by
differentiation and connectedness. An invariant lift
commutes with every internal $\mu$ and hence preserves
the ideal on right multiplication. Changing that right
multiplier by an element of the ideal changes all products
by elements of the ideal. Thus $Q$ has a right $D$-action,
$D$ is an algebra, and the outside $\mu$ gives an algebra
map from $U=U(\mathfrak{gl}(V_0))$ to it.

For $0<i<s$ take $p_i$ a maximal minor on the first $n_i$
rows of $X_1\cdots X_i$, nonzero on standard inclusions.
As a function under pullback it has internal character
$\det h_i$. In the rational function field adjoin
$$
              w^2=\prod_{0<i<s}p_i^{\,n_{i+1}-n_{i-1}} .
$$
Use the free rank-two algebra even when the right side
is a square. The unit $w$ determines commuting extensions
of all coordinate derivatives by the product rule, since
any derivation killing the field also kills $w$.
At $V_i$ the trace on $E$ of an infinitesimal change
$A_i$ is $(n_{i+1}-n_{i-1})\operatorname{tr}A_i$.
Therefore $\mu(\mathfrak l)$ kills $w$. In particular
$[1]\ne0$ in $Q$.

For the center use the Weyl identity before balancing
in [AH5](../ac/hom.md). On the arrow with sizes
$n_{i-1},n_i$ substitute $z\mapsto\partial,\ d\mapsto-x$.
Indeed $\sum_a z_{ja}d_{ka}+n_i\delta_{jk}/2$ becomes
$-\sum_a x_{ka}\partial_{ja}-n_i\delta_{jk}/2$.
The right action becomes the domain action with positive
half shift. A central word of shifted polynomial $f$
on the left equals the right operator with polynomial
$u\mapsto f(-u,\rho_{c_i})$. At an internal vertex
write $R_i$ for the incoming action and $L_{i+1}$ for
the outgoing one. They commute and their sum kills
$[1]$ on Lie letters. Hence
$$
                  R_i(a)[1]=L_{i+1}(S a)[1]
$$
for every enveloping word $a$, by moving its last letter
first, where $S$ is the antipode. The latter negates
the shifted variables up to reversal. Indeed after
reversing a negative, diagonal, positive PBW word and
negating its letters, conjugate by the reversing
permutation matrix. This restores the PBW order by
groups. The diagonal substitution is negative reversal,
which fixes $\rho$. Apply [I38](packet-growth.md).
Thus the two minus
signs cancel. The last zero arrow contributes the
trivial representation with parameter $\rho_{c_s}$.
The outside central scalar in $D$ is exactly $f(\lambda)$.
For a single block this is the entire calculation.

For surjectivity give variables and derivatives degree
one. Averaging identifies $\operatorname{gr}D$ with
$(\operatorname{gr}Q)^L$. The latter is a quotient of
the polynomial invariants subject at least to the
leading internal relations
$$
                  Y_iX_i=X_{i+1}Y_{i+1}.
$$
It suffices to use these relations before taking
invariants. Lift an invariant symbol to tensors by
averaging. By [the balanced tensor calculation](../ac/hom.md)
its internal indices contract in pairs at each vertex.
Thus it is a sum of products of entries of paths with
external endpoints and traces of closed internal paths.
Cut at intermediate external visits. Replacing each
$Y_iX_i$ by the next product increases total depth for
fixed length, so an internal closed path vanishes
by rotation at a minimum. Every external path becomes
a single trip to depth $j$ and back, the matrix
$(X_1Y_1)^j$ by applying the same rule to successive
length-two trips. A path passing the last vertex gives
zero. The entries of $-X_1Y_1$ are the outside symbols.
Products lift by invariant right multiplication.
Subtract such polynomials of the given leading degree
and descend in degree. This proves the first surjection
in
$$
                 U\twoheadrightarrow D\twoheadrightarrow U/I_\lambda .
$$
For the second, the first kernel is proper over the
central character, hence contained in the greatest
ideal by [Z1](../ac/trace.md). Equality of these kernels
is unnecessary.

## I56. Equivariant simplicity and recovery of the competitor

Via I55 regard $M$ as a $D$-module and form
$P=Q\otimes_D M$. Act by $L$ through operator conjugation
on $Q$ and by $K$ simultaneously on both factors. The
actions are well defined by covariance of the quotient
maps, locally rational on finite representative spans
by [A1](../ac/linear.md), and compatible with the Weyl
action. Their differentials are exactly $\mu$.
Internally the right term in the commutator vanishes
in $Q$. Externally it cancels the action on $M$ by
balancing over $D$. The average $Q\to D$ is right
$D$-linear and splits the inclusion. Its tensor with $M$
is the averaging projection on $P$, as seen on pure
tensors. Consequently
$$
                   P^L=[1]\otimes M\simeq M
$$
with its original pair operators. This proof requires
no flatness of $Q$. The indicated copy generates $P$
over $\mathcal W$, since every class of $Q$ is
obtained from $[1]$. A finite Lie generating set of
$M$ suffices by I55.

Any proper equivariant Weyl submodule has zero invariant
space, since this space would otherwise be a nonzero
subpair of $M$ generating $P$. The sum of all such
submodules still has zero invariants by averaging
each finite sum. Divide by it. The result $W$ is
equivariantly simple and $W^L=M$ by exactness of
averaging. Any equivariant isomorphism recovers an
isomorphism of the given pairs.

We specify what happens on forgetting the group.
A Weyl submodule is stable under the identity component.
Indeed the Lie actions are Weyl operators and one can
work on each finite group span, using exponentials in
local coordinates. The same applies to Lie submodules
of $M$. The general linear factors are connected.
For the determinant cover with positive total dimension
one positive-dimensional factor can be written as a
diagonal scaling times a special linear matrix. The
scale is specified by the square of the root divided
by the other determinants, leaving connected parameters.
Special linear matrices are products of elementary
matrices and paired diagonal scalings by elimination.
The orthogonal group has at most two components by
[the identity group calculation](../parabolic/mixed.md).

For either module choose a maximal ordinary proper
submodule, which exists by finite generation and union
of chains. The intersection of its finitely many
translates is equivariant and proper, hence zero.
Thus the module embeds in a finite sum of ordinary
simples and is itself a sum of finitely many simples.
For clarity, a maximal partial direct sum of the given
coordinate summands disjoint from the embedded submodule
is complementary to it, since every omitted simple then
lies in their sum with the submodule. Projecting the
coordinate summands gives the asserted decomposition.
Isotypic parts are permuted transitively since the sum
over an orbit is equivariant. In the connected case
there is ordinary simplicity. In the orthogonal case
we shall use the **whole** equivariant module to retrieve
$M$. For word estimates one may project any ordinary
Lie summand of $M$ into an ordinary Weyl summand of $W$
where it is nonzero. This injection intertwines the
outside actions and retains annihilation by
$\mu(\mathfrak l)$, since those operators lie in
$\mathcal W$ as well.

## I57. Keeping the signs when exchanging variables

Pull back at each internal vertex to the determinant
cover $z_i^2=\det h_i$ and multiply the original action
by $z_i^{n_{i+1}-n_{i-1}}$. In the unitary rows pull
back on the two outside blocks to their separate
determinant covers, taking $z_+z_-$ for the original
root when present. Multiply by $(z_+z_-)^{n_1}$.
A zero block makes no contribution. In the real row
the orthogonal Lie algebra has zero trace and we make
no outside change. These fixed twists add
$\operatorname{tr}_E/2$, so the differential is $v$.
The deck bits, where $b$ denotes value $(-1)^b$, are
$$
 b_i=c_i+c_{i+1}\pmod2\quad(0<i<s),\qquad
 b_+=b_-=\delta+n_1\pmod2
$$
on the indicated positive-dimensional spaces. A zero
bit descends to the matrix group by taking the fixed
part of the quadratic coordinate algebra. The pullbacks
are onto the original groups, and undoing the twists
before taking $L$-invariants recovers the original
module. An absent outside block has no new cover.
For total dimension zero the sector was fixed separately.

On an invariant summand $E_1$ of positions exchange
$x_a\mapsto\partial'_a,\ \partial_a\mapsto-x'_a$.
This preserves the brackets with inverse given by
the reverse exchange and a minus sign. The linear
change of variables is transported to the dual one.
Reordering the product gives
$v_E(A)\mapsto v_{\rm new}(A)+\operatorname{tr}_{E_1}A$,
so the symmetrized $\mu$ is transported exactly.
Multiply the strong action by $\det_{E_1}^{-1}$ to
restore the new $v$. The correction is an ordinary
character and changes no bit. On full exchange dualize
the spaces and transpose arrows to view the new
positions as an inward chain. This takes each Lie
letter to its negative transpose, preserving all
word levels and internal annihilation. It inverts the
determinants, leaving the same parities. These are
algebraic changes of Weyl generators with the stated
group corrections.
