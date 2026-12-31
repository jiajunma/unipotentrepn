# Normalized sections for a pair

[JAMS §§4.1, 9.6](https://doi.org/10.1090/jams/1082) · [#335](https://github.com/jiajunma/unipotentrepn/issues/335) · [#511](https://github.com/jiajunma/unipotentrepn/issues/511) · [#689](https://github.com/jiajunma/unipotentrepn/issues/689)

## N1. The section and the bracket

Use a real parabolic $P_0$ with Levi and nilpotent radical of
complexified Lie algebras $\mathfrak l$ and $\mathfrak n$. Write
$\mathfrak q=\mathfrak l+\mathfrak n$, $K_0$ for the full maximal
compact, $H_0=K_0\cap P_0$ for the compact Levi, $K,H$ for their
algebraic complexifications. Keep all lifts. We use the matrix
decompositions
$$
 G_0=K_0P_0,\qquad
 \mathfrak g=\mathfrak k+\mathfrak q,\qquad
 \mathfrak k\cap\mathfrak q=\mathfrak h .
$$
Let $X$ be a module for $(\mathfrak l,H)$ with compatible, locally
algebraic compact action. Inflate it by zero on $\mathfrak n$. Use
$\tau_z=d\sigma+\rho_{\mathfrak n}+z\chi$ where $d\sigma$ is the
Lie action of $X$, $\rho_{\mathfrak n}(U)=\tfrac12
\operatorname{tr}(\operatorname{ad}(U)|_{\mathfrak n})$, and $\chi$
is an $H$-invariant scalar Lie character vanishing on
$\mathfrak h+\mathfrak n$. The trace vanishes on brackets, on
strictly upper blocks and on the compact real Lie algebra by
unimodularity of a compact group (the positive determinant absolute
value is a homomorphism with compact image). It is invariant under
all of $H$, first on $H_0$ and then by density. Thus $\tau_z$ is an
$H$-covariant Lie action with the original compact differential.

Use regular sections
$$
  I=(\mathbf C[K]\otimes X)^H,\qquad F(kh)=h^{-1}F(k).
$$
A section is a finite sum of scalar regular functions times vectors.
For $Y\in\mathfrak g$ split $v_Y(k)=\operatorname{Ad}(k^{-1})Y$
linearly as $Z_Y+U_Y$ in $\mathfrak k+\mathfrak q$. Define
$$
  \xi_YF(k)=-dF_k(kZ_Y),\qquad
  D_YF=\xi_YF+\tau_z(U_Y)F.                                   \tag{N1}
$$
The entry derivatives are regular, including on the local sheets
where twice the sheet coordinate is invertible. The formula does
not depend on the splitting. Adding $B\in\mathfrak h$ to $Z_Y$
and subtracting it from $U_Y$ gives canceling contributions
$d\sigma(B)$ and $-d\sigma(B)$. At $kh$ use
$\operatorname{Ad}(h^{-1})(Z_Y,U_Y)$ and right covariance to
get $D_YF(kh)=h^{-1}D_YF(k)$. The corresponding substitution at
$g^{-1}k$ for left translation by $g\in K$ proves covariance
with $\operatorname{Ad}(g)Y$. For $Y\in\mathfrak k$ choose
$Z_Y=v_Y$ to recover the compact differential.

For the bracket first fix a linear splitting on all of $K$.
Then $\xi_X v_Y=[Z_X,v_Y]$, where in this calculation $X,Y$ are
Lie letters. Differentiate the coefficient $-kZ_Y$ in the direction
$-kZ_X$ and subtract in reverse order. The vector-field part of
the commutator uses the compact term
$\xi_XZ_Y-\xi_YZ_X-[Z_X,Z_Y]$ with the minus sign of (N1).
The multiplication part is $\tau_z$ applied to
$\xi_X U_Y-\xi_Y U_X+[U_X,U_Y]$. The sum of these two Lie terms is
$$
 [Z_X,v_Y]-[Z_Y,v_X]-[Z_X,Z_Y]+[U_X,U_Y]=[v_X,v_Y].
$$
Splitting independence now gives $[D_X,D_Y]=D_{[X,Y]}$.
The calculation takes place on finite spans of coefficient vectors
for the letters used. It works over $\mathbf C[z]$ and at every
specialization.

Evaluation at one on a compact test $T$ gives
$\operatorname{Hom}_K(T,I)=\operatorname{Hom}_H(T,X)$ with inverse
$A\mapsto(v\mapsto(k\mapsto A(k^{-1}v)))$. For admissible $X$ the
right hand side is finite since $T|_H$ is a finite sum of simple
types. The section functor is exact. Tensoring over the field is
exact and a lift of an invariant may be averaged inside its finite
translate span. This also proves exactness after imposing a given
central character.

## N2. Induction in stages

Take a second real parabolic in the Levi with compact Levi $H_1$.
Use its preimage in $P_0$ for the finer flag. A section with values in
the inner section space is carried to $F(k)(1)$, and the inverse sends
$f$ to $F(k)(h)=f(kh)$ for $h\in H$. These are regular finite sums,
by the coproduct of matrix entries, and inverse by covariance. All
groups here are the actual inverse images on the cover. A pair of
lifts acting through a common central kernel is divided out once.

For a Lie letter take $v=Z+U+N$ in the compact, outer Levi and
radical spaces. Inside the Levi take $U=Z'+U'+N'$ in its compact,
new Levi and radical spaces. The inner compact derivative at one
acts as $-d f_k(k Z')$. Together with the outer derivative it is
the term for $Z+Z'$. The remaining action is the given action at
$U'$ plus both scalar normalizations. The outer trace is a
character, zero on the compact and on $N'$ (strict triangularity
on the outer radical by ordering the finer blocks). The finer
radical has the original radical as an ideal and the inner radical
as quotient. The trace on a preserved subspace plus the trace on
the quotient is the trace on the whole. This identifies both
normalizations. An inducing character can be included in $X$
before this computation. We have proved the identity on the
normalized pairs at every parameter, irrespective of reducibility.

## N3. Specializing to the given Levi extension

For JAMS 9.5 write $K'_0$ for the smaller compact and take an
admissible finitely generated smaller pair $X$ with the specified
extension. The commuting linear part of the Levi preserves each
full $K'_0$-isotype. This follows on a product first. On the
metaplectic cover the lifted factors commute as well, since the
commutator of lifts is locally constant in the discrete kernel,
and the smaller metaplectic group in positive rank is connected.
In rank zero the smaller lift is central. The compact square-root
description gives the kernel on the product. The differentiated
linear action commutes with the smaller Lie action.

Take all the full $K'_0$-isotypes met by a finite generating set.
Their sum $D$ is finite dimensional by admissibility. If
$U'_j$ denotes the smaller word filtration, $F_jX=U'_jD$ is
therefore stable under the linear action and its Lie operators.
It is a good filtration for the joint pair, with the linear symbols
identically zero. Thus the joint graded module is the smaller one
on the zero linear section, including the actual action on each
multiplicity space. Each ideal layer for the product bound restricts
to the identical layer for the smaller bound, since the variables of
the zero factor act by zero. Each joint compact multiplicity is
finite by restriction of a finite test to $K'_0$.

Suppose the extension is given on the representation in Proposition
9.5. Use compact approximation and differentiation in V1–V2 for
the given smaller action. A continuous operator commuting with it
preserves the compact-finite space and commutes with every Lie
operator by taking derivatives there. The algebra of such operators
embeds by restriction in $\operatorname{End}D$, since $D$ generates
and the compact-finite vectors are dense. In particular the span of
the actual operators of the commuting linear group is a
finite-dimensional algebra. Coordinates of each one in a fixed
basis are continuous by evaluation on $D$. The representation into
its units is smooth. On one-parameter groups this follows by taking
logarithms of commuting matrices near one, solving the continuous
additive equation and subdividing, then using products of
exponentials for local coordinates. Consequently the joint action
is smooth with this differential. The joint compact-finite vectors
coincide with the smaller ones. The inclusion from the smaller side
uses precisely the finite full isotypes, and restriction gives the
other inclusion.

On each central part take the product of lifts. Its diagonal kernel
acts trivially, so the two deck signs coincide. The projectors
$(1\pm\zeta)/2$ for the central involution $\zeta$ split sections,
filtrations and all their quotients. Every power of an ideal and
every point fibre is computed separately in a finite direct sum
by applying its projections and inclusions. The two weak readings
therefore add. If the original action is genuine only the negative
part occurs. The rank-zero cover still has these projectors.

## N4. The localized axis on a joint symbol

For a real isotropic flag take the positive, strictly decreasing
split entries $\alpha_h$ on its successive quotients, zero on the
residual space and $-\alpha_h$ on the opposite blocks. The compact
decomposition of C1 applies successively by orthogonalizing the
flag in the positive metric and extending the frame by $L$.
The parabolic is the nonnegative weight space for $A$ with these
entries. Its intersection with the compact algebra is its zero
compact weight space because the involution interchanges opposite
weights. Hence $H=Z_K(A)$ and the tangent sum of N1 holds.

Use on each linear factor the ordinary trace pairing. The
trace-dual inclusion of the Levi symbol has blocks
$$
 \iota(y)=
 (Z_1/2,\ldots,Z_l/2,y',-Z_l^t/2,\ldots,-Z_1^t/2).
$$
The transpose uses the opposite $B$-duality. Pairing with the
opposite infinitesimal blocks $U,-U^t$ gives exactly
$\operatorname{tr}(Z U)$. Self-adjointness of $Z$ for
$B(L-,-)$ gives anticommutation with $L$ for the inclusion.
The scalar $\chi$ obtained from
$\prod_h|\det_{\mathbf C}(g_h)|^{2z\alpha_h}$ is
$\operatorname{tr}(A\,\cdot\,)$, since the complex traces are
real on both real and quaternionic linear blocks. It is zero on
compact and radical letters. The same formula makes sense for an
abstract pair as a Lie character.

Take the joint filtration generated by all Levi letters. With
$\mathcal M=(\mathbf C[K]\otimes\bigoplus_j F_jX\,t^j)^H[s]$
and $s=tz$, the compact derivative and normalizing scalar in (N1)
preserve filtration, the Levi part raises it by at most one and
the slope acts in degree zero. Consequently the operator
$t D_Y$ at $z=s/t$ is defined over $\mathbf C[t,s]$ and at $t=0$
it is multiplication by the coordinate
$$
 \operatorname{tr}\big(Y\operatorname{Ad}(k)(sA+\iota(y))\big).
$$
Indeed $\iota(y)$ and $A$ are perpendicular to both the compact
and radical letters, and (N1) gives this equality of operators
before taking a radical. Each compact isotype is finite free over
the parameter ring. Choose a basis of the finite multiplicity
space $\operatorname{Hom}_H(T,X)$ adapted to its increasing
filtration and multiply each basis element by $t$ to the power
where it first occurs. Compact averaging gives
$\mathcal M/t\mathcal M=(\mathbf C[K]\otimes\operatorname{gr}X)^H[s]$.
For a single plane and N3 this specializes to
$\operatorname{Ad}(k)(sa+y')$ with $a=(1,0,-1)$.

For the given smooth model use the same restriction as in C3.
Evaluation and all the inverses there apply to joint finite
multiplicities. Products of the local factorizations for the flags
give smooth local representatives. Differentiating at the original
parameter yields (N1), since to first order
$\exp(-uY)k=k\exp(-uZ)\exp(-uU)$, with $U$ here including the
radical. Thus the compact-finite part of ordinary normalized
induction has exactly this action. This comparison uses a given
realization only.


## N5. Effective coordinates, invariants and point fibres

For a finite equivariant symbol module $N$ on the Levi slice with
nilpotent support, take $R$ the polynomial algebra on that slice
modulo $\operatorname{Ann}N$. Put $\mathcal B=\mathbf C[K]$ and
$D=\mathcal B\otimes R[s,s^{-1}]$. Take $T\subset D$ generated over the Laurent
scalars by the entries of
$x=k(sA+\iota(y))k^{-1}$. Use the convention of N4. Write $q=kAk^{-1}$.
The case $N=0$ gives the zero section module directly.

There is an integer $m\ge1$ for which $\iota(y)^m=0$ in matrices over
$R$. Indeed the power with exponent at least $\dim V$ vanishes on
the support, so a power of the ideal generated by its entries is
zero. Take the product of the two exponents. Interpolate a polynomial
$p$ congruent to $\beta$ modulo $(t-\beta)^m$ for every distinct
eigenvalue $\beta$ of $A$. This is possible by the Euclidean
algorithm since the moduli are coprime. On each fixed block it follows
that $p(x/s)=q$ after conjugation. Thus the entries of $q$ belong
to $T$. The identity $\iota(y)=k^{-1}xk-sA$ and a linear left inverse
of $\iota$ give $D=\mathcal B T$, meaning the span of products.

For the right action on $\mathcal B$, the algebra $\mathcal B^H$ is generated by
the entries of $q$. Here is a proof using finite compact averages.
On $K_0$ the orbit coordinates separate the right $H_0$-cosets
by the centralizer calculation. The matrix $A$ is Hermitian for
the defining positive metric (its blocks are orthogonal), so the
complex conjugate coordinates of $q$ there are also linear in
its entries. Thus the polynomial algebra in them is dense on the
compact image by the max and min proof of CFM1. A continuous
invariant descends continuously since the surjection to the image
is closed. For $f\in \mathcal B^H$ its left translates span a finite-dimensional
space. On this space convolution by $b_j$ in V1 is invertible for
large $j$. Write $f=b_j*f_0$ there. The function $f_0$ remains
right invariant. Approximate it uniformly by polynomials in $q$
on $K_0$. Convolving each polynomial keeps it a polynomial by
left translation of the matrix entries. The images all lie in
one finite-dimensional space, since after change of variables the
kernel uses only translates of the fixed polynomial $b_j$. The
polynomials in $q$ in that space form a closed linear subspace.
The limit $f$ belongs to it, and equality on $K$ follows by V1.
Conversely $q$ is right invariant. This proof also applies when
the coefficient algebra contains a sheet coordinate.

The entries of $x$ are invariant under the combined right
translation and Levi action. On $D=\mathcal B T$ average the $\mathcal B$-coefficients
of any invariant expression, keeping the $T$-factors. The preceding
argument gives $D^H=T$. In the finite $D$-module
$\mathcal B\otimes N[s,s^{-1}]$ take the $D$-span of all invariant vectors.
It is generated by a finite list of those vectors by Noetherianity.
Averaging the coefficients in an expression for any invariant proves
that this list generates
$P^\times(N)=(\mathcal B\otimes N)^H[s,s^{-1}]$ over $T$.

The possible values of $q$ at closed points of $T$ are in $KA$.
Indeed the equation $\prod_\beta(q-\beta)=0$ and the traces of the
polynomial spectral projectors give semisimplicity and exactly the
fixed multiplicities. The slice conditions hold. The opposite
eigenspaces pair perfectly for $B$ and are interchanged by $L$. Isometries for
$B(L-,-)$ on the positive spaces extend by $L$ to the negative
ones and an isometry of the remaining graded space completes
the transporter. It lifts to $K$. These polynomial tests also show
that the base orbit is closed.

Reduce first by $q=A$ and $s=s_0\ne0$. Taking invariants commutes
with this quotient for the algebra and the module. Average a lift
for surjectivity and average coefficients of the invariant
generators of the ideal for the kernel. In $\mathbf C[K]$ the
equations of $q=A$ give exactly $\mathbf C[H]$. Multiplying by
$k$ turns them into the linear off-block equations of $kA=Ak$.
The remaining equations are precisely the block group equations,
including the sheet relation. Their algebra is reduced. Indeed
Cayley or general linear charts and their translates give reduced
localizations at every complex point. A square root of a unit is
monic with invertible derivative, and the finite free extension
embeds over the chart into its extension over the fraction field,
where the quadratic algebra is reduced. The open charts cover by
the maximal ideal test.

Evaluation at one now identifies the two quotients with $R$ and
$N$, with inverse $v\mapsto(h\mapsto h^{-1}v)$. The remaining
entries act by $s_0 A+\iota(y)$, so the fibre at $s_0 A+\iota(y_0)$
is exactly $N/\mathfrak m_{y_0}N$ with the full $H_{y_0}$ action.
Conversely imposing this matrix and parameter already imposes
$q=A$ by interpolation, also when the fibre vanishes. Translation
gives all points and their stabilizers, since a stabilizer centralizes
the recovered $q$. In particular the punctured support consists
exactly of the translates of $sA+\iota(\operatorname{Supp}N)$.
These equalities of modules commute with extension of the base
field. For invariants use the kernel of the difference of the
coaction and the trivial coaction, which commutes with flat scalar
extension. This justifies evaluation after extending a path field,
including its extra square roots.

## N6. Specialization on the actual pair

For a finitely generated admissible joint Levi pair $X$ with its
joint good filtration the comparison is
$$
 [\operatorname{gr} I]=
    \partial_s [P^\times(\operatorname{gr} X)]                 \tag{N6}
$$
in the equivariant group on the nilpotent slice. This holds with
any good filtration on the left. Use N4 at the given parameter
and N5 for finite generation after setting $t=0$ and inverting
$s$. The nilpotence needed there follows from B2 on the joint pair.

Apply C6 to these precise covariants. Its proof uses finite free
compact isotypes, generation of the localized reduction by
homogeneous columns and the isometry pair detector of CLF1–CLF3
on the auxiliary quotient. The last quotient is a pair for the
**target**, so the same detector applies for any number of Levi
blocks. This supplies a finite generating space at $(t,s)=(1,0)$
even if the first columns do not span at that point. Adjoin its
homogeneous lifts as in C7. The resulting finite lattice gives
both localized reductions. The two parameters act injectively
separately by the inclusion in the original covariants.
Consequently S3–S4 give (N6). By D1 the target cone consists
of finitely many locally closed orbits. S1–S2 give equality of
supports with the special fibre of the closure in N5 and equality
of every stabilizer class on the open orbits of a common bound.
If there is no flag the parabolic is the group itself. Take
$A=0$ and $\iota$ the identity. The section identifies by
evaluation with the original pair and the family is constant,
so (N6) holds also in this case.

For the extension in JAMS 9.5 use the filtration of N3. This
sets the linear symbol to zero. Restriction to the actual compact
model intertwines all operators by C3, so the transported
filtration has identical graded modules, ideal layers and fibres.
The moderate estimates in C8 use this finite generation only
after the compact calculation. There is no globalization step.


## N7. The hypotheses on the given realization

In the smooth application the smaller action has the two chain
conditions on the compact-finite pair. Local finiteness lets us
take the compact span of any finite list. If no such span generates,
adding one more vector at a time gives an infinite strictly increasing
chain of pair submodules. Thus the pair is finitely generated. B2
gives a good symbol supported in the assumed nilpotent bound.
By V1–V2 the same annihilator can be used on the given space.
The compact-finite vectors are dense and each differentiated word
is continuous. Equality of the infinitesimal operators from the
scalar definition follows by separation.

Here are details of admissibility in this argument. For an equivariant
finite module on a finite union of orbits and a finite compact test
$T$, induct on the number of orbits in the support. Empty support gives
zero by finite generation. Filter by powers of the ideal of the reduced
support as in B4. On a reduced layer, restrict to an open orbit of that
support. The layer there is locally free by translating a free open on
a component. Evaluation of intertwiners from $T$ in one fibre has
finite-dimensional image. Its kernel consists of maps with image
vanishing along the entire orbit by equivariance. That vanishing
submodule is finite by Noetherianity. It has smaller support, since
on the orbit a section of a free module vanishing in every fibre is
zero by reducedness. Apply induction to it and use additivity of
multiplicities on finite filtrations by compact projection. D1
supplies the finite orbit condition here. Finally every finite list
of intertwiners into the original pair lands in one filtration piece,
where its multiplicity is bounded by that of the whole symbol by
compact splitting. This proves the required finiteness even if
admissibility was not included separately in the definition.

For the growth conventions the defining Cartan blocks have singular
values $e^{t_i}, e^{-t_i}$ with their prescribed repetitions and
possibly ones. Indeed conjugating the compact-orthogonal split
two-plane by its sum and difference basis gives the two exponentials.
Orthogonal quaternionic partners repeat the same values, and compact
multiplication preserves them. Thus
$w=\max(1,\|g\|,\|g^{-1}\|)$ in the positive defining metric and
$v=\exp\sum_i|t_i|$ obey $w\le v\le w^{\max(1,r)}$ for $r$ coordinates.
For $r=0$ both weights are one. Changing the fixed matrix norm
only changes constants. This proves both required changes of
polynomial bound for C8, allowing an exponent for each seminorm.
A continuous seminorm of the smooth section topology is bounded
by a constant times a finite sum of defining seminorms by
homogeneity and continuity at zero. This also handles the
restriction to the closed subspace of equivariant sections.
