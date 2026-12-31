# The two simple operators and the regular bimodule

[Flag geometry and coherent classes](flags.md) · [#176](https://github.com/jiajunma/unipotentrepn/issues/176) · [Counting v4 §3.7](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=24)

## S6. A correspondence on supports

Use $M^0\xrightarrow{i}M$ and $M^0\xrightarrow{q}M_s$
of S2 and allow unchanged auxiliary flags. Use also their
restrictions with $x$ constrained to a fixed locally closed
set, in particular a single point. If there are additional
conditions on the auxiliary flags they must be independent
of the flag being changed. These give the same projective
line bundle for $q$. The section $\sigma=x\bmod\mathfrak u_P$
of $\mathcal L_\alpha$ still makes sense. On a coherent
module $D$ use the map
$$
                D\otimes\mathcal L_{-\alpha}
                       \xrightarrow{\ \sigma\ } D .
$$
Define $i^![D]$ to be the class of its cokernel minus
that of its kernel. Both modules live on the zero scheme
by the local scalar equation. Retain just the reduced
support in the sense of S3. The homology sequence proves
additivity. In particular this operation makes sense even
when $\sigma$ vanishes identically. For a module on a
closed support in a larger space one obtains the same
class before and after closed extension, since the map
is literally the same map of modules. The operation
commutes with restriction to opens and flat base change
by exactness.

Define $q_!$ by the class of the kernel minus the class of
the cokernel of the two-chart difference on each product
chart of the projective line bundle. We detail the facts
about this definition. Over an affine base with ring $A$
a coherent sheaf on $\mathbf P^1_A$ is a quotient of a
finite sum of twists of its structure sheaf. Clear the
powers of the two projective coordinates on finite sets
of generators by S3. Do this once more on the kernel.
The entries of the resulting map between sums of twists
are homogeneous forms, since compatible sections of
$\mathcal O(b)$ have precisely the monomials of degree
$b$ with both exponents nonnegative by the two Laurent
expansions. Thus this is the sheaf of a finite graded
module. PS1–PS3 give finite cohomologies and compatibility
with localization. In particular this also proves the
claim for sections supported on a closed subscheme.

For changes of charts, compare two standard covers using
the double alternating complex of their intersections.
In each chart and each overlap the other cover is
principal after trivializing the degree-one twist.
The augmented complex on a principal cover is exact in
all degrees. For a given cocycle clear a common power
$f_i^b$ of each denominator in the terms with first
index $i$, choose $\sum a_i f_i^b=1$ and insert that
index with coefficient $a_i f_i^b$, summing in $i$.
Choose the powers large enough to kill any discrepancies
of cleared expressions on the finitely many overlaps.
The alternating identity gives a preimage in positive
degree and gives gluing in degree zero. This proves the
comparison by eliminating the augmented rows and columns.
Triple covers prove compatibility of comparisons. The
comparisons are functorial and commute with flat pullback
by exactness, so in particular carry the actions over
the torus and satisfy their multiplication identity.
Kernels and cokernels glue and the long exact sequence
gives additivity on classes. This proves the same claims
for the pullback of the bundle to any base. Extension
along a closed inclusion of the base commutes with
$q_!$, by the same affine difference map. The support
is contained in the image of the original support,
which is closed locally on the base. Indeed a fibre
of homogeneous equations is empty exactly when the
homogeneous quotient vanishes in some degree and hence
all larger degrees, an open condition by the finite
coefficient matrices and the radical test of FA3.
Use a finite presentation of the closed support on
projective space as above.

The pullback $q^*$ is exact, being locally polynomial
extension, and $i_*$ is closed extension. Set
$$
       T_s[D]=[D\otimes\mathcal L_{-\alpha}]
                         +i_*q^*q_!i^![D].                   \tag{T}
$$
By S2 this preserves the prescribed supports of $M,Z$
and their parts defined by the unchanged variables,
including $x$. All operations here can be performed on
sheaves with these supports in the ambient space. For
a sheaf on the reduced support this agrees with applying
the two-term map there, then pushing and pulling on the
projective line over the reduced image, by the closed
extension calculation and S3. In particular no flatness
of the given support over the $x$-space is required.
These definitions also give (T) without torus action
and commute with forgetting the action.

On ordinary classes (T) preserves the filtration by
dimension of support, in the sense of the support
categories of S3. Indeed $i^!$ lowers the bound by
one. To check this, use ordinary structure sheaves
of irreducible sets up to smaller terms by S3 and
induct on the bound. Outside the identically vanishing
case the equation cuts a proper closed subset, with
zero kernel by integrality. In the identically vanishing
case the difference of the two line classes drops by
one by trivialization on a dense open and graph
comparison. Here even the graph comparison takes
place inside the zero set. The direct image does not
increase dimension by O1, and $q^*$ adds at most one
by the product charts. Thus there is a well-defined
operator on the ordinary top quotient of every preserved
support. If $T_s$ is calculated on an arbitrary smaller
subset, its output support is allowed to include the
refinements above its cut. The same dimension bound holds.

## S7. Calculation at torus fixed points

For the first variable work on $M$ or on $M\times X$,
including sheaves supported on $Z$. Write $f_u$ for
$\chi$ at $x=0$ and first flag $\dot u B$, suppressing
the unchanged flag. Let $\eta=u\alpha$. The value on
$M^0$ of $i^!$ is $f_u$. Indeed use local weight
coordinates, first the section coordinate of function
weight $-\eta$, then the other coordinates. The first
Koszul homologies are exactly the two modules defining
$i^!$, and the alternating character after the remaining
Koszul complex gives the equality. Conversely the value
of $i_*$ multiplies by $1-e^{-\eta}$, by S4.

On $M_s$ at the partial flag let $h$ denote the
alternating character test of $q_!i^!$. It is the Euler
character of the alternating restriction to the projective
line computed by the Koszul complex of the base variables.
In detail use the affine weight chart at that partial
flag, including the other flag and vector coordinates,
and use the two invariant line charts. The partial flag
representative from the opposite root product makes the
torus action on the line the rank-one action conjugated
by $\dot u$. Tensor the chart complex with the base
Koszul complex of finite free modules. Computing chart
cohomology first gives the test on the base. Computing
Koszul homology first gives sheaves on the line over
the point and their Euler character. The two alternating
sums agree. Filter the finite double complex by rows or
columns and successively take the induced differentials
on homology. From the first page with both operations
taken the spaces are finite dimensional, each further
differential cancels equal characters of opposite parity,
and the last terms are the graded pieces of the same
total homology. Equivalently one lifts a cycle through
one further row at each stage and takes its next
boundary, with the process finite by the two bounds.
The two endpoint values of this alternating restriction
are $f_u,f_{us}$ by adjoining the line coordinate to
the base Koszul complex. The value on pullback from the
base is $h$ at both endpoints by the free line direction.

On that projective line with tangent weight $-\eta$
at the first endpoint, the Euler character of a class
of values $a,b$ is
$$
                         \frac{a-e^\eta b}{1-e^\eta}.
$$
Indeed the structure sheaf and the sheaf of the first
endpoint generate over $R$ by S3–S4 applied to the
affine complement. For the former the pair is $(1,1)$
and the Euler character is $1$ by the two-chart Laurent
calculation. For the latter it is $(1-e^\eta,0)$ and
the Euler character is again $1$. This proves the
identity after clearing the nonzero denominator in $R$.
Consequently the value of (T) is
$$
     e^{-\eta} f_u+
       (1-e^{-\eta})\frac{f_u-e^\eta f_{us}}{1-e^\eta}
                       = f_{us}.                               \tag{P}
$$

For $Z$ write $f^L_{u,v}$ and $f^R_{u,v}$ for measurements
in $M\times X$ and $X\times M$ respectively. Then
$$
     E(u)f^L_{u,v}=E(v)f^R_{u,v},\qquad
     E(u)=\prod_{\beta>0}(1-e^{u\beta}).
$$
To check the possible zero weights, first use the extra
torus of S1 with vector character $z$. Push to
$\mathfrak g_{\rm ss}\times X\times X$ in both ways.
For the first inclusion the conormal weights give
$$
       (1-z^{-1})^{\mathrm{rank}\,\mathfrak g_{\rm ss}}
                       \prod_{\beta>0}(1-z^{-1}e^{u\beta}),
$$
since the quotient by the first nilradical has Cartan
and negative root directions. This is a coordinate
subbundle calculation as in S4, using the transported
Lie coordinates. The other inclusion gives the same
formula with $v$. Cancel the common Laurent factor
before setting $z=1$. S4 supplies enough lifted classes
to give the desired equality on every class.

Thus in the left coordinates the first operator permutes
$u$ to $us$, and the second sends $f_{u,v}$ to
$E(v) f_{u,vs}/E(vs)$. These are two commuting Weyl
actions, since the latter is a diagonal conjugate of a
permutation in the fraction field. They satisfy the
group laws on $K_T(Z)$ by the injectivity in S4.
Every top generator $[Z_w]$ has an equivariant lift
by its structure sheaf. Forgetting the action and using
S6 therefore gives the same group laws on top ordinary
cycles, with complex coefficients henceforth.

## S8. A cyclic diagonal

Let $\delta$ be the class of the diagonal $M$ in $Z$.
In the first ambient space its values are
$\mathbf 1_{u=v}E(v)$ by the conormal of the flag
diagonal. The two formulas of S7 give identical values
on $\delta$ for the left and right operator of the
same simple root. Thus $T_s^L\delta=T_s^R\delta$ on
the top quotient too.

For $\ell(sw)=\ell(w)+1$, $T_s^L[Z_w]$ equals
$[Z_{sw}]$ plus terms of pair length at most $\ell(w)$.
To prove this, recall the boundary statement of S1.
Changing the first flag over its partial flag raises
the possible length by at most one by S2. A contribution
at length $\ell(w)+1$ therefore requires the short
open stratum, and only the position $sw$ is possible.
On that stratum $\sigma$ is one independent coordinate
by S2, so the Koszul class is the divisor structure
sheaf. Over the partial orbit the short flag is its
unique regular section, and forgetting the flag on
the divisor is an isomorphism onto the incidence over
that partial orbit. There is no boundary contribution
there, since either possible position over it has
length at least $\ell(w)$. Thus near the generic point
the direct image is its structure sheaf in degree zero
only. One may restrict to the open excluding images of
the boundary, which are closed by S6. Pulling back gives
multiplicity one over the long stratum by the product
charts. The line twist term keeps the original position.
This proves the formula with coefficient and sign.

Applying the formula from the right end of any reduced
word shows that $T_w^L\delta$ is $[Z_w]$ plus terms of
smaller length. These vectors form a basis by S1 and
S3. Commutation together with the equality on $\delta$
now gives
$$
      (a,b)T_w^L\delta=T_{awb^{-1}}^L\delta .
$$
This identifies the ordinary top of $Z$ with the regular
bimodule, including the side of the inverse and the
normalization of the simple reflections.
