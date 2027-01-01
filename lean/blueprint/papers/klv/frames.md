# The partial flags with the compact group retained

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Flag coordinates](../casian/coordinates.md) · [Graded tests](graded.md)

We calculate on the actual classical groups of §6. In particular
the group acting at an orbit can be disconnected and its covering
kernel acts. The local calculations are related to
[Davis–Vilonen, §5](https://arxiv.org/abs/2202.08797).
We give the derivation with the shifts of M5. In the genuine
symplectic case one must also allow a circle of twice the period
in the action. This changes which systems can occur at the two
points on a projective line.

## R1. The frames

Let $R$ be a positive system in the abstract Cartan. A flag $y$
with a marking $\xi$ has positive roots $\xi R$. Write $G_c$
for the connected **complex** matrix group (6.1), and $J$ for
the algebraic group of F1 acting on the flag variety $Y$.
Use the given homomorphism to $G_c$, including in the two
covering cases. Take $\widehat G=G_c$ except that for an odd
orthogonal group with roots take its spin cover. Put
$\widehat J=J\times_{G_c}\widehat G$. Write $N$ for the positive
maximal unipotent group, $A$ for the abstract torus of
$\widehat G$ and
$$
              X=\widehat G/N\longrightarrow Y.
$$
This is a right $A$-torsor. On the opposite affine charts of F2
the lifts are the products of negative root elements. They and
their translates give algebraic sections. Thus one may equally
construct $X$ by gluing the products with $A$. It is
quasi-projective, being a product over $Y$ of punctured lines
associated to a character basis of $A$.

Here are details on the only extra cover needed in this
construction. Use the Clifford relations $u^2=(u,u)$ for
the complex symmetric space. The ordered square-free monomials
in an orthonormal basis are a basis by commuting, and by acting
on the exterior algebra with exterior multiplication plus
contraction and comparing top terms. An even product of unit
vectors acts on the space by the product of their reflections
by the relations. Every special isometry is obtained this way.
For a unit vector and its image either their difference is
nonisotropic and its reflection matches them, or their sum
is nonisotropic and one uses it and a second reflection to
adjust the sign. Continue on the orthogonal complement. The
kernel consists of the scalars $1,-1$, by commuting with
each basis vector and using reversal of products. Conversely
these equations on an even Clifford element, namely reversal
equal to inverse and conjugation preserving the vector space
with determinant one, characterize this group by the same
lifting and kernel calculation. This is an algebraic double
cover. On the open sets of the successive reflection choices
the lifts are regular on adjoining square roots of units.
They exhaust both sheets and give local étale products.
Root unipotents lift by exponentiating the corresponding
bivectors, since the conjugation differential on bivectors
is the skew algebra isomorphism by the relations. These
bivectors act nilpotently in the Clifford representation for
root vectors, since a sufficiently high power would shift
the eigenvalues of a diagonal bivector beyond its
finite spectrum.

In coordinate orthogonal planes a rotation of angle $z$ lifts
to $\cos(z/2)+u v\sin(z/2)$ for an ordered orthonormal pair
$u,v$ with the rotation sign chosen accordingly. Distinct
planes commute. Thus the torus over the diagonal torus is
connected and its cocharacters in the matrix coordinates
are the integer vectors of even sum. Indeed on each plane
the multiplicative parameter in the lift is squared downstairs,
and the kernel for the product of these plane lifts consists
of sign vectors of product one. This proves the description
algebraically as well. The root groups and this torus
generate the cover by F2 and inclusion of the kernel,
so the cover is connected. In particular $2e_i$ is primitive
there. The other coroots in this row, and every coroot in
the remaining rows, are primitive by their entries $1$ or
$-1$. For each simple $\alpha$ the rank-one subgroup is
therefore $\mathrm{SL}_2$. In detail, the triple acts in a
faithful linear representation by sums of integral highest
weight strings. They integrate by the symmetric powers
of the two-dimensional representation, agree with the
exponential on the two elementary root groups and hence
map into $\widehat G$. The only possible nonidentity kernel
is $-1$, which is excluded by primitivity. This argument
also applies to the lifted action by left multiplication
in the Clifford algebra.

## R2. The full stabilizer character

Fix $q$ in the marked coset, $t=q+\rho_R$ and a positive
integer $d$ with $dt$ a character of $A$. One can use the
same even multiple throughout by the coordinate residue
calculation T2. Act on $X$ by
$$
     (j,a)x=j x a^{-d},\qquad (j,a)\in\widehat J\times A.
$$
There is one orbit over each $J$-orbit in $Y$. Write
$\tau_y:\widehat J_y\to A$ for the action on the right
torsor over $y$. Its restriction to the lifted compact
Cartan is evaluation in the marked torus. The stabilizer
at $x$ over $y$ is given by $a^d=\tau_y(j)$. On it use
$$
                   \chi_x(j,a)=\sigma(j)\,a^{-dt}.                \tag{K11}
$$
Here $\sigma$ is a character of the actual compact Cartan
$T$, of differential $\xi t$ on its Lie algebra. Extend
algebraically over its complexification and trivially on
the unipotent part of $J_y$ as in F4. At all these Cartans
the compact groups in question are abelian by T3. Thus
(K11) has zero differential and gives a finite component
character. Conversely require on the subgroup projecting
to the identity of $J$ the value $a^{-dt}$. Multiplying
by $a^{dt}$ now gives a representation factoring through
$J_y$ with the prescribed differential. The projections
are surjective because the torus power map and the finite
cover are. This proves by F4 and M4 the bijection with
simple systems. Impose the actual primed condition on
$\sigma$ throughout. The kernel values persist in every
stalk of the middle extension by uniqueness of its
linearization. The same statement holds on the central
deck subgroup acting trivially on the base. Along a
right change of frame $x\mapsto xh$ a loop in $h$ has
multiplier $\exp(2\pi i\langle t,\lambda\rangle)$ for
winding $\lambda$, by lifting $a=h^{-1/d}$.

We specify how to keep the paper labels fixed when the
system $R$ varies. Write $R_0$ for the positive roots of
v4 and $\delta_R$ for (4.2) with $\xi R$. Set, additively,
$$
 \sigma_R=\Gamma_q|_T+\delta_R-\delta_{R_0}+p_y,\qquad
 p_y=\det(\mathfrak k\cap\mathfrak n_y)|_T .                      \tag{K12}
$$
The difference of the deltas is an integral sum of roots
by reversing opposite pairs. It is evaluated on the whole
$T$ through the matrix group. The determinant equals
the character of L1. In fact the fixed part of the positive
root spaces consists of the compact imaginary letters and
one diagonal for each complex pair of positive letters
exchanged by $\theta$. The restrictions of the two letters
to $T$ agree. Thus the differential and the inverse of
(K12) are exactly those of L1, after changing positive
system. The formula uses no choice of a square root on a
component. For $q\mapsto q+\lambda$ in the coset it adds
$\xi\lambda$ to $\sigma_R$. This preserves (K11), since
on the stabilizer $a^{d\lambda}=\tau_y(j)^\lambda$.
In particular the graded orbit basis and its bar are
unchanged by these simultaneous translations. The same
calculation on $\widehat J_y$ allows temporary twists by
any character of $A$ if its full action over the kernel
is kept. All orbit dimensions in M5 on $X$ exceed those
on $Y$ by the same $\dim A$.

## R3. Forgetting one line

Let $\alpha$ be simple for $R$, $P$ the corresponding minimal
enlargement of the Borel and $U$ its unipotent radical. Write
$Z=\widehat G/(U\cdot\mathrm{SL}_2)$ for the frame space of
the partial flag. Its torus is $A/\alpha^\vee(\mathbf C^\times)$.
There are maps
$$
 X\xrightarrow{b}X_\alpha=\mathbf P(V)\xrightarrow{\pi} Z,\qquad
                 X=V\setminus 0,                                \tag{K13}
$$
where $V$ is a two-plane bundle with volume over $Z$.
Indeed the fibre group over $Z$ modulo $U$ is the rank-one
group of R1, and its quotient by its positive unipotent
subgroup is the first nonzero column. The transition maps
act by determinant-one matrices. To construct the charts,
multiply the negative root groups outside the Levi,
then use a lift of the quotient torus. The first factors
are the open cell of the partial flag. This follows also
by projecting the chart of F2, putting the negative simple
letter last by normality of the opposite radical. Its
saturation is open by the local sections of the flag map,
or by the double coset test with the opposite parabolic.
The inverse on this open cell is obtained from the graph
of the parabolic as in F2, using a grading element with
exactly this Levi as zero space. A lift of the quotient
torus exists since the coroot is primitive. Translate the
charts to cover the base. This constructs $Z$ as a torus
torsor over a projective partial flag variety, and the
maps of (K13) algebraically. For projectivity one may take
the image of $Y$ in the Grassmannian of parabolic
subalgebras. Its stabilizer is $P$ by the root and double
coset test, and the preceding charts identify the image.
The scaling on $V$ is right multiplication by the coroot.

We describe the fibre orbits over a fixed partial flag.
The variable torus of $Z$ does not affect the following
projective action since one can compensate a torus
displacement by a $d$-th root. Choose a stable Cartan
at $y$ by F3 and use physical roots for this computation.
The Lie algebra of the partial stabilizer acts through
the fixed letters of $\mathfrak k$ lying in $\mathfrak p$.
A root pair contributes its fixed diagonal just when both
letters lie in the parabolic. In the rank-one quotient
only the two simple letters and the Cartan can contribute.

* If $\alpha$ is compact imaginary the image is the
  whole projective rank-one group. If it is noncompact
  imaginary the connected image is the diagonal torus.
* If $\alpha$ is complex, its restriction to the compact
  Lie Cartan is nonzero, since otherwise it would be real.
  Exactly one of $\theta\alpha,-\theta\alpha$ is positive.
  The image is an upper Borel for $\theta\alpha>0$ and
  a lower Borel for $\theta\alpha<0$. The normalizer
  preserves its unique fixed line. Thus there is one
  point $l$ and its affine complement $h$. The former
  is at the positive choice $\theta\alpha>0$. Opposite
  lines of the marked Cartan give representatives of
  both and their compact Cartan is the same.
* At a real root use W2. The connected image is the
  torus with generator $D$. The real flag lies in the
  punctured line between its two eigenlines, and these
  eigenlines are the noncompact imaginary flags of W2.
  Conversely in the noncompact imaginary case the
  punctured line gives the real choice. To see the
  latter assertion directly, take compact coroot $D$
  and opposite noncompact letters $X,Y$ normalized by
  real conjugation $\bar X=Y$ and $[X,Y]=D$ with
  $\bar D=-D$. The sign follows from positivity of
  the Cartan form on the noncompact part, by pairing
  the bracket with $D$. The real split generator
  $-X-Y$ and the compact generator $iD$ give exactly
  the two bases of W2.

In the last case at the real representative set
$$
  a_\alpha=\alpha|_T,\quad T_+=\ker a_\alpha,\quad
  C=\exp(\mathbf R k),\quad m=\exp(\pi k/2),\quad r=m^2,
$$
with the lifts specified by the Lie algebra paths.
For an endpoint the compact Cartan is $T_+ C$ and
$T_+\cap C=\langle r\rangle$. Indeed the circle is
transitive on the open projective orbit after
complexification. Every partial stabilizer element is
then a product of an element of that torus and an
element stabilizing the real flag. The latter group
is given by F4. Its connected unipotent radical has
trivial image in the normalizer of a torus. Its Cartan
acts in the rank-one plane projectively by the sign
$a_\alpha$. The elements with value $-1$ exchange
the two eigenlines and the others centralize the
rank-one group. The circle fixes the real line
projectively exactly at multiples of $\pi$ by the
two-dimensional calculation, and these elements
centralize the original Cartan. These facts prove the
assertions, using the compact parts in the commuting
torus products. More explicitly, for the endpoint
stabilizer one can first remove the unipotent part
by projection to the common Levi. An element in the
kernel belongs to $U$, and those fixing the endpoint
Cartan among these are trivial by root weights. The
lift of the compact product is therefore the full
compact centralizer, with the stated intersection.
In the lifted groups the same argument retains every
central kernel element. In the complex case the
partial group is already the point stabilizer. Its
unipotent radical supplies the translations, so the
common Cartan accounts for all component comparisons.

## R4. Descent along integral scaling

Write $\tau=\langle t,\alpha^\vee\rangle$ and first suppose
$\tau\in\mathbf Z$. Choose a character $\omega$ of $A$
with $\langle\omega,\alpha^\vee\rangle=1$ and replace the
label by
$$
        t^0=t-\tau\omega,\qquad
        \sigma^0=\sigma-\tau\omega\circ\tau_y .                    \tag{K14}
$$
This leaves (K11) unchanged. Now the scaling parameter
on the right has differential zero on the coroot
and its finite stabilizer acts trivially there. The
system descends under $b$. In chart terms the system
in the punctured line is constant and the trivialization
by the scaling action is independent of the choice of
$d$-th root. These trivializations satisfy descent on
overlaps. They give the inverse to smooth pullback
shifted by one, also for middle extensions by T4.
The statement about triviality is required on the
scaling subgroup, with no quotient taken on the acting
compact group. On $X_\alpha$ use $\widehat J$ and the
remaining powered torus. The normalized characters
(K9) agree above and below by M2, with the shift
canceling the dimension change.

Over a partial orbit call systems at different strata
matched if they come by restriction from the same
system on that partial orbit, allowing decomposition
of this restriction. The following are the complete
rules.

* In the complex case each system extends uniquely
  in this sense and the two are matched by equality
  of $\sigma^0$ on their common lifted Cartan. Indeed
  the connected translations in R3 identify the
  affine fibre with the line and do not affect
  components. The stabilizer at a point of this line
  maps onto the component group of the partial
  stabilizer. In fact the quotient is an affine
  line, so the component
  groups agree by path lifting. For the compact
  imaginary case the quotient is a projective line
  and the same argument applies.
* In the torus case an open system extends exactly if
  $$
                   \sigma(r)=(-1)^\tau .                         \tag{K15}
  $$
  Indeed the obstruction is the action of the
  intersection with the lifted connected rotation
  group, generated by its element over angle $\pi$.
  Its matrix in the lifted rank-one group is
  $\alpha^\vee(-1)$, so (K14) on this element is
  trivial exactly in (K15). More explicitly, one
  circuit in the punctured line lifts along the
  rotation torus to this element or its inverse.
  It has trivial partial torus displacement.
  The quotient of the partial stabilizer by the open
  stabilizer is connected, hence the map on components
  is onto, with kernel generated by that circuit
  by path lifting. The connected unipotents act
  trivially here too.
* If $a_\alpha=1$ there are two separate endpoints.
  Each extending open character has one matched
  character at each endpoint. Conversely either
  determines that open character. If $a_\alpha\ne1$
  there is one endpoint orbit. An endpoint character
  determines a pair of extending open characters
  differing by $a_\alpha$. For the proof, after
  (K14) the endpoint character is trivial on the
  lifted rotation subgroup and is determined on
  $T_+$ with the partial torus factor. Before (K14)
  the rotation differential is $\tau$ at one
  eigenline and $-\tau$ at the other. On lifted
  $T_+$ the torus evaluations at all lines agree,
  since these elements centralize the triple.
  The two extensions across an index-two quotient
  of the abelian actual $T$ exist by taking the
  two square roots of the given value of a
  representative squared. The common intersection
  and the value on the kernel are already prescribed.
  This proves both directions and keeps the actual
  deck character.

All these tests use only the image of the indicated
circuits, so include a nonfaithful action. For later use,
at the real flag and either endpoint the restrictions of
$p_y$ to $T_+$ coincide. In fact the two fixed nilpotent
spaces in its determinant are both $\mathfrak k\cap
\mathfrak u$ by the rank-one projection in R3.

## R5. The integral operator

On the symbols after R4 take the graded compact fibre
test followed by pullback and shift $[1]$. Denote the
operator by $U_\alpha$. Its matrix is as follows. Each
letter denotes the corresponding $E$ of M5, $h$ is open
on the line and $l$ is at a point. Only matched labels
occur. Unmatched open labels go to zero.

For a compact imaginary line the multiplier is
$-(v+v^{-1})$. For a complex line,
$$
      U_\alpha l=h-v^{-1}l,\qquad U_\alpha h=l-vh .
$$
For two separate endpoints put $L=l_1+l_2$. Then
$$
 U_\alpha l_i=h-v^{-1}L,\qquad
 U_\alpha h=(1-v^{-2})L+(v^{-1}-v)h .
$$
For exchanged endpoints and the two open characters,
$$
 \begin{aligned}
 U_\alpha l &=h_++h_--2v^{-1}l,\\
 U_\alpha h_\pm &=(1-v^{-2})l-vh_\pm+v^{-1} h_\mp .
 \end{aligned}                                                    \tag{K16}
$$

Here are the computations including the meaning of the
operator on an arbitrary character. In a fibre stratum of
dimension $i$, for output stratum of dimension $j$, multiply
the ordinary graded compact Euler test by
$(-v)^{j-i-1}$. This is (K9) with the common base dimension
canceled and the shift included. The point, affine line and
projective line have tests $1,v^2,1+v^2$ by the two sphere
classes and the point sequence of H5. In the punctured line
a nontrivial finite monodromy gives zero by lifting to a
power cover, since its deck rotations act trivially on
the two compact cohomologies. For trivial monodromy the
top class has weight two and trivial action. The other
class is the quotient of the two weight-zero endpoint
classes by their diagonal, in degree one, so it carries
the exchange sign. Thus for exchanged endpoints the
push from $h_\pm$ has test $v^2 \chi_\pm-\chi_\mp$
on the partial stabilizer, for the two extending
characters $\chi_\pm$. The push from $l$ is
$\chi_++\chi_-$ by the two-point induction. Both
restrict to the same endpoint character, which explains
the coefficient $-2v^{-1}$. These calculations give
all displayed formulas.

For an equivariant middle extension $B$, the result is
the character of
$$
                       \pi^*\pi_* B[1]                            \tag{K17}
$$
on $X_\alpha$, identifying the descended $B$ by R4.
In fact M2 permits the partition of the fibre test
into the indicated strata. Apply M4 on each, lifting
to the translations on an affine orbit and to a power
cover of the rotation torus on a punctured orbit.
For the full projective line the two usual charts
and their point decomposition use the elementary
unipotents and the opposite representative, with
the top and bottom action as above since projective
automorphisms preserve orientation. On the punctured
orbit inversions also lift to a power cover after
choosing a root of the constant scalar, and on the
affine orbit changes of lift act on the top class
by degree one. M4 gives the stated stabilizer
calculation even on stalk complexes. Proper base
change now gives (K17). Its projective push is
split with semisimple layers by M3 and P8, taking
a summand of a composite projective image from a
smooth source. To see directly that a summand
has this property, take its idempotent on the
split object. It is triangular by T4. The projection
onto its diagonal images and inclusion from these
images are inverse up to a strictly triangular
error on each image, hence invertible there by a
finite geometric series. Smooth shifted pullback
preserves the splitting and the middle extensions
by T4–T5, with semisimple leading systems since the
linearizations give finite component representations.
The same conclusion follows by pulling a middle
extension through the projective bundle charts.
Conjugate duality commutes with the proper image
and smooth normalized pullback by T1 and orientation.
Consequently (K17) has bar-fixed character by M5.
As the $B_\gamma$ form a basis, $U_\alpha$ commutes
with bar.

## R6. Orbit dimension

For a stable Cartan let $s_y$ be its split dimension,
including any central part, and let $b_y$ be the number
of positive roots sent negative by $\theta$ in these
coordinates. Up to a constant independent of $y$,
$$
                     \dim J y=(b_y+s_y)/2+\mathrm{constant}.
                                                                    \tag{K18}
$$
Indeed put $c,n$ equal to the numbers of compact and
noncompact positive imaginary roots, $p$ to the number
of unordered complex pairs positive on both entries,
$q'$ to the number of pairs with just one positive
entry, and $r'$ to the number of positive real roots.
Here pairs for $q'$ are orbits of $\theta$ on individual
roots, so a mixed quadruple supplies two. If the Cartan
has dimension $a$, then
$$
 \dim J_y=a-s_y+c+p,\quad
 \dim J=a-s_y+2c+2p+q'+r',\quad b_y=q'+r'.
$$
This proves (K18) with constant $(\dim J-a)/2$.
The same count applies to any full flag of a Levi
with the induced involution. In particular it works
with a fixed nontrivial center and groups with more
than one component.
