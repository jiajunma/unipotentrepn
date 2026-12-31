# Leading coefficients and the two parameter conventions

[H1–H4](hecke.md) · [H5–H11](lefschetz.md) · [#721](https://github.com/jiajunma/unipotentrepn/issues/721) · [Counting v4 §3.6](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=23)

Use the special representation convention of
[Lusztig, §3.1](https://arxiv.org/abs/1602.02106).
We verify its algebra, labels and degree test here.
The equal-parameter leading coefficient argument follows
[Lusztig, §§13–15, 18](https://arxiv.org/abs/math/0208154).
The last step relates the test directly to the generic
degree at zero. We use neither a classification of families
nor uniqueness of a special representation as an input.

## U1. The unique term in a trace

In the conventions of H1 write
$$
 C_x C_y=\sum_z f_{xy}^z C_z,\qquad
 A(z)=\max_{x,y}\deg_v f_{xy}^z,\qquad
 \gamma(x,y,z)=[v^{A(z)}]f_{xy}^{z^{-1}} .
$$
The first two quantities are invariant under reversing
the product and inverting all labels, by H1. Every
$f_{xy}^z$ is symmetric in $v,v^{-1}$ by bar invariance.
The coefficients of $f_{xy}^z$ and of all $h_{u,z}$
in the expansion of $C_z$ are nonnegative integers by
H2, H3 and H9, using respectively the decompositions of
$B_x B_y$ and the upper graph layers of $B_z$.
In particular $A(z)$ is finite and nonnegative, using
the product with the unit. Set
$$
       \Delta(z)=\min\{j:[v^j]h_{1,z}\ne0\}.
$$
This exists. Indeed $\deg h_{u,z}\le\ell(z)-\ell(u)$
when nonzero, with coefficient one in degree $\ell(z)$
for $u=1$. Induct using (H) for $z=xs>x$. The coefficient
at $H_u$ before subtraction is $h_{us,x}$ plus either
$v h_{u,x}$ for $us>u$ or $v^{-1} h_{u,x}$ otherwise.
These meet the bound, and for $u=1$ only $v h_{1,x}$
attains it. The subtractions have strictly smaller upper
bounds. Also $\Delta(z^{-1})=\Delta(z)$ by inversion.

The coefficient of the unit gives
$$
       \sum_z f_{xy}^z h_{1,z}
         =\tau(C_x C_y)=\sum_t h_{t,x^{-1}}h_{t,y}
         \in \delta_{x^{-1},y}+v\mathbf Z[v] .
$$
By positivity there can be no negative power on the
left in any individual term. By symmetry of $f$ this gives
$A(z)\le\Delta(z)$. Call $d$ distinguished if equality
holds. For each $y$ the product $C_{y^{-1}}C_y$ has
a unique label $d=d(y)$ supplying the constant term.
It is distinguished, with
$$
 [v^{A(d)}] f_{y^{-1},y}^d=[v^{\Delta(d)}]h_{1,d}=1 .
$$
Conversely for any distinguished output $d$ the top
coefficient can be nonzero only for inverse inputs,
since it supplies a constant term. A maximizing product
exists, so every distinguished output occurs in this
way. Inverting the product preserves it, hence $d=d^{-1}$
by uniqueness.

## U2. Moving the top coefficient

Use the left and right arrows on the $C$ basis given by
a nonzero output of multiplication by a simple $C_s$ on
the indicated side. Products with general elements only
give reachable outputs, since the simple generators
generate. The same arrows between different labels
arise after setting $v=1$, by (H). An element $z$ has
left descent $s$ if and only if $C_s C_z=(v+v^{-1})C_z$.
In fact the image of left multiplication by $C_s$ over
the fraction field is precisely the span of the labels
with that descent by (H). Hence right multiplication
preserves each such span. The reversed assertion also
holds.

Suppose $z\to z'$ is a left arrow with $z'\ne z$
and $[v^k] f_{xy}^z>0$. If $s$ gives this arrow then
$sz>z$, so $sx>x$ by descent preservation in $C_x C_y$.
In $C_s(C_x C_y)$ the coefficient at $C_{z'}$ retains
a positive coefficient in degree $k$, since the arrow
has a positive constant coefficient and no cancellation
is possible. In $(C_s C_x)C_y$ the first factor is
a sum with nonnegative **constant** coefficients, as
$sx>x$. Therefore for some $x'$ one has
$[v^k]f_{x'y}^{z'}>0$. This proves in particular that
$A$ cannot decrease along a left arrow, by using a
maximizing product. Inversion gives the right version.

Next we prove
$$
          A(d(z))=A(z),\qquad
          \gamma(x,y,z)=\gamma(y,z,x).                       \tag{C}
$$
First suppose the first equality holds at $z$, put
$d=d(z)$ and $n=A(z)$, and suppose $\gamma(x,y,z)>0$.
The output $z^{-1}$ is reachable from $x$, so $A(x)\le n$.
Compare coefficients of $v^{2n}C_d$ in the two
associations of $C_x C_y C_z$. Every contributing
intermediate label $u$ has $A(u)\le n$ by monotonicity,
so both factors must contribute their degree $n$ terms.
With the first two multiplied first, U1 forces
$u=z^{-1}$ and gives $\gamma(x,y,z)$. With the last
two first, U1 forces $u=x^{-1}$ and yields
$[v^n] f_{yz}^{x^{-1}}$ times zero or one. Since this
is nonzero, $A(x)=n$ and the two cyclic coefficients
agree.

Prove the first equality by descending induction on
$A(z)$. We have $A(d(z))\ge A(z)$ since $d(z)$ occurs
in $C_{z^{-1}} C_z$. In case of strict inequality the
first equality already holds at $d=d(z)$. Apply the
preceding paragraph to $\gamma(z^{-1},z,d)=1$.
It gives $A(z^{-1})=A(d)$, a contradiction. This proves
the equality everywhere. Cycling the nonzero coefficients
then gives (C) also for the zero coefficients.

## U3. Cells and the leading algebra

A nonzero $\gamma(x,y,z)$ implies that $y$ and $z^{-1}$
belong to the same left cell. Indeed $C_x C_y$ reaches
$z^{-1}$ on the left, and the cyclic product $C_z C_x$
reaches $y^{-1}$ on the right from $z$. Invert the latter
path. The cyclic variants hold too. In particular $y$
and $d(y)$ are left equivalent. Since $d(y)$ is an
involution, $y$ and $y^{-1}$ are in one double cell.

Every left arrow of equal $A$ stays in one left cell.
For $z\to z'$ choose a maximizing product $C_x C_y$
at $z$ and apply U2 with $k=A(z)$. This gives a
maximizing product at $z'$ with the same second factor
$y$, so both outputs are left equivalent to $y$. Moreover
$d(z)=d(z')$. Indeed one can start with the product
$C_z C_{d(z)}$ maximizing at $z$ by cyclicity in (C).
The new maximizing product $C_{x'} C_{d(z)}$ at $z'$
gives $\gamma(z'^{-1},x',d(z))>0$ by cyclicity. Thus
$x'=z'$ and $d(z)=d(z')$ by U1. As $A$ is constant
on a cell, $d$ is constant on each left cell. Every
distinguished element is $d(y)$ for some $y$, hence
there is exactly one per left cell. Reversal gives
the arrow assertion for right cells. Therefore any
two-sided path at constant $A$ stays within one double
cell.

Use a complex basis $t_z$ with multiplication
$$
            t_x t_y=\sum_z\gamma(x,y,z^{-1})t_z .
$$
A nonzero term has all three indices in the same
double cell by the preceding paragraph. On a cell of
value $n$ this multiplication is the coefficient of
$v^{2n}$ in the following associativity test, one
degree $n$ from each product. More precisely in the
coefficient at an output of this cell of either
association of three factors in the cell, every
intermediate index must still have $A=n$, by monotonicity
at both steps. Thus comparing $v^{2n}$ gives associativity
of the displayed multiplication there. Products between
different cells vanish. The sum of the distinguished
$t_d$ is the unit. For $t_y t_d$ a nonzero output $t_z$
requires $\gamma(z^{-1},y,d)>0$ by (C), forcing
$z=y,d=d(y)$ with coefficient one. Inversion gives
the left version. Write $J$ for this algebra and
$J_{\mathcal C}$ for each cell summand, with unit
$e_{\mathcal C}$.

## U4. The ordinary character attached to a cell

On the span of a cell $\mathcal C$ take the matrices
of left and right multiplication in the $C$ basis with
rows and columns restricted to this cell. These are
commuting Hecke actions with one parameter. Indeed this
is the principal span modulo strictly reached terms,
since a path leaving the cell cannot return. This also
defines the bimodule at any nonzero parameter.

The two actions still commute with **independent**
parameters. For left multiplication by $C_s$ the matrix
is $N_s+(v+v^{-1})E_s$ for a constant matrix $N_s$
and the diagonal projector $E_s$ onto left descents
by (H). Along a right cell the left descents are constant
by preservation in both directions in U2. By U3 every
right arrow in this matrix space stays in a right cell.
Consequently $E_s$ commutes with every right matrix
at any parameter. Changing just the left parameter
therefore preserves commutation, and the generators
suffice.

Identify the cell space with $J_{\mathcal C}$ by the
indices. If the right parameter is $u$ and the cell has
value $n$, taking $[u^n]$ in right multiplication by
$C_y$ for $y\in\mathcal C$ gives right multiplication
by $t_y$. The left action therefore commutes with
the right regular action of $J_{\mathcal C}$ and is
left multiplication by its value at $e_{\mathcal C}$.
Combining cells gives a unital algebra map
$$
 \psi_v(C_x)=
       \sum_{d\ {\rm distinguished},\, z\sim_L d}
                                  f_{xd}^z(v)t_z .           \tag{J}
$$
Indeed outputs on the same double cell as $d$ in
this left product are in its left cell by U3. The
corresponding right calculation uses left multiplication
by $t_y$. Inversion identifies the two regular actions
with the appropriate reversed indices.

At $v=1$ the map is injective. A kernel element acts
by zero on every cell subquotient of the regular
representation. Order the double cells with targets
before sources and filter by initial segments.
Multiplication by any element of the kernel lowers
this finite filtration. The kernel is therefore a
nilpotent two-sided ideal, zero by the matrix blocks
of L9. Dimensions agree, so $\psi_1$ is an isomorphism.
Its determinant also proves that $\psi_v$ is an
isomorphism over $\mathbf C(v)$, regular with regular
inverse at one. Under $\psi_1$ the ordinary left types
of $\mathcal C$ are precisely the simples on which
$e_{\mathcal C}$ acts as one, since the left action
is the left regular action of that summand. For the
right types with inverse right group action the same
list follows by duality in the matrix blocks of the
original group algebra and I5. Thus (J) is exactly the
cell assignment by the specialized leading algebra.

## U5. Generic degrees with the sign fixed

For an ordinary irreducible $E$ let $\mathcal C_E$
be the cell just computed. Use the character $\chi_E(v)$
obtained by $\psi_v$ from the $J$-module for $E$. This
labels every generic simple with its actual specialization
at one. There is no choice of permutation: the
primitive central idempotents pulled back from $J$
are regular at one and act on each generic simple
as zero or one. Specialization to a given irreducible
fixes these values uniquely.

The generator with eigenvalues $q,-1$ in the usual
generic degree convention is $T_s=v^{-1}H_s$ with
$q=v^{-2}$. Thus $C_s=v(T_s+1)$, as in the primed
basis with square-root parameter $v^{-1}$. For the
trace $\tau$ of H1 let $s_E$ be the Schur element,
so that the trace on the block is $s_E^{-1}$ times
ordinary matrix trace. A trace is of this form by
testing matrix units, with nonzero scalar by
nondegeneracy. The dual bases $H_w,H_{w^{-1}}$ give
$$
              s_E(v)=\frac1{\dim E}
                   \sum_w\chi_E(v)(H_w)\chi_E(v)(H_{w^{-1}}).
$$
Indeed the element representing the character under
$\tau$ is $s_E$ times the block identity. Expand it
in the dual bases and take its character. The generic
degree is $\sum_w q^{\ell(w)}/s_E(v)$, with the sum
as numerator. Only its order at $q=0$ will be used.

Put $n=A(\mathcal C_E)$. By (J) all the character
values on $C_x$ have no power below $-n$. Some value
attains this bound. In fact for $x$ in the cell the
coefficient of $v^{-n}$ of (J) in that summand is
$t_x e_{\mathcal C_E}=t_x$ by symmetry and U3.
Their sum over distinguished $x$ in the cell therefore
has trace coefficient $\dim E$. Since the change from
$C_x$ to $H_x$ is unitriangular and the off-diagonal
entries vanish at zero, these bounds and leading
coefficients are the same on $H_x$. For real $v>0$
away from the finitely many bad specializations the
two values on $H_w,H_{w^{-1}}$ are conjugates. Indeed
the real left regular simple-generator matrices are
symmetric in the orthonormal $H$ basis by H1. An
irreducible occurs as an invariant subspace and the
adjoint of every word preserves it. Thus there is
no cancellation of the leading sum of squares and
$s_E(v)$ has order $-2n$ at $v=0$.

Finally $H_w(v)\mapsto(-1)^{\ell(w)}H_w(v^{-1})$
identifies the two algebras by the simple multiplication
rule and preserves the trace. It specializes to the
sign twist, so by the central idempotent argument
$s_E(v)=s_{E\otimes{\rm sgn}}(v^{-1})$. The numerator
of the generic degree has constant term one in $q$.
Consequently its order at $q=0$, measured in $q$
even if computations use its square root, is
$$
              A(\mathcal C_{E\otimes{\rm sgn}}).             \tag{G}
$$
For $u\in\mathcal C_E$ the cell on the right is that
of $bu$, $b$ longest, by H11 and the identification
of dual cell actions there. It also contains $ub$,
since inversion preserves each double cell and
$u^{-1}$ lies in the same cell. This verifies the
longest-element convention in the independent test.
Explicitly, special means the least symmetric degree
of $E$ equals the order (G). This definition makes
sense before one knows whether a cell contains any
such representation. The argument covers products,
empty sets of simple generators and fixed directions,
the latter having no effect on least degree by L10.
