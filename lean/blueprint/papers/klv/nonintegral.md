# Changing the flag system across a nonintegral root

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Frames](frames.md) · [Graded tests](graded.md)

In this calculation $q$ stays fixed in abstract coordinates.
At a simple root $\alpha$ for $R$ we pass to $R'=s_\alpha R$.
Labels at either end use (K12). The marked flag for the same
$\xi$ changes to the opposite line of its Cartan. Primes on
orbit symbols refer to the second system.

## S1. The determinant correspondence

Suppose $\tau=\langle q+\rho_R,\alpha^\vee\rangle$ is
nonintegral. Write $s=s_\alpha$. In (K13) form
$$
 W=\{(x,x')\in X\times_Z X:\det(x,x')=1\},\qquad
                      p_1,p_2:W\to X .
$$
Both maps are smooth affine-line bundles. For example the
solutions for $x'$ differ by a multiple of $x$, with
algebraic sections when one coordinate is nonzero. Right
multiplication by $a$ on the first frame is accompanied by
right multiplication by $s(a)$ on the second. Indeed at a
first frame $gN$ the second frames are
$g\exp(z e_\alpha)\dot s N$ with the opposite representative
chosen to give determinant one. Commuting $a$ past the
root element rescales $z$ and commuting it past $\dot s$
gives $s(a)$. Thus in old torus coordinates the new twist
is $s t$ modulo integral characters. Specifically
$t'=q+\rho_{R'}=t-\alpha$ in the fixed abstract coordinates,
so the twist in old frame coordinates is
$s t'=s t+\alpha$. Use this last integral shift in (K11).
The same argument identifies the required kernel and deck
values on the two sides, since $s$ fixes central elements
and the extra shift is a root of the matrix group.

For a middle extension $B$ on $X$ take
$$
                         p_{2!}p_1^*B[1].                         \tag{K19}
$$
Compactify $W$ over $x'$ by all first lines in $V$. The
missing section consists of the line of $x'$ itself.
The extension of $p_1^*B[1]$ there has zero stalk and
costalk, and is a middle extension. To check this even
over a singularity of $B$, trivialize $V$ locally over $Z$.
Use as independent coordinates the first line with a
regular nonzero section $w$, the nonzero coordinate of the
second frame along $w$, and $z=\det(w,x')$. Shrink near
the missing section and complete $w$ by a volume mate.
Then $x=w/z$ off that section. Along the scaling variable
the linearization of $B$ identifies this pullback with
the exterior product of its restriction at $w$ and the
rank-one system in $z$ of multiplier $\exp(-2\pi i\tau)$,
times the constant system in the extra coordinate. This
follows first after the power cover by equivariance, then
by descent with its scalar kernel action. The punctured
disc cochains are the two-term complex with differential
multiplier minus one, hence vanish. The same applies to
the dual. The external product calculation or product
boxes of T1 now prove the two vanishings, and T4 gives
the assertion about the extension.

Consequently (K19) is a projective image of that middle
extension, and is isomorphic to its conjugate dual with
its linearization. On the open correspondence the leading
system is pulled from the finite algebraic cover of the
input orbit. Thus M3 and P8 apply on the compactification.
It follows as in R5 that (K19) splits with semisimple
layers and has bar-fixed character. Its graded stalk
tests are computed by compact cohomology on the affine
line. Indeed the term on the missing section is zero,
so M2 on this partition gives the graded identification.
Over each piece on the line we can use the input object
with its original grading by the smooth pullback rule.
This proves bar compatibility once the following tests
are used linearly on the symbols $E$. As before, from
an input piece of fibre-orbit dimension $i$ to an output
of dimension $j$ multiply the ordinary graded compact
Euler contribution by $(-v)^{j-i-1}$, with $i$ the
dimension **before** deleting the line of $x'$.

## S2. The local monodromies

The nonintegral possibilities in §6 have
$\tau\in\mathbf Z+\tfrac12$ by T2. A compact imaginary
line cannot occur with a label. Indeed the compact
rank-one action would give integral coroot differential,
since the compact rank-one algebra integrates from
$\mathrm{SU}(2)$ and the circle closes at $2\pi$.
Here one can use the symmetric power integration of R1
on a faithful representation of $J$, with the real
compact circle mapping into its compact form by
exponentiation. The same period test excludes a
noncompact imaginary endpoint whenever its rotation
closes at $2\pi$.

For clarity, the sole exception to this last period
in the given groups is the genuine metaplectic line
of a real long root, including its two imaginary ends.
In the matrix groups closure follows in the elementary
rank-one matrices since $\exp(2\pi k)$ acts as the
identity in every integral string of R1. The determinant
cover in unitary type splits on this path since the
rank-one group has determinant one. In the symplectic
case use the compact determinant description T3. At a
noncompact imaginary flag, the coroot circle maps into
the diagonal of $\mathrm U(n)$ after compact conjugacy.
The two-coordinate coroots have even total winding and
the single-coordinate coroots have odd total winding.
Indeed the compact torus acts by the choice of one line
from each opposite pair on the defining unitary space.
For a coroot fixed by $\theta$ the rotated compact
subtorus here can also be read directly from the
two-dimensional strings. A two-coordinate coroot has
two nonzero unit weights up to signs on this space, and
a long coroot has one. To see that the nonzero weights
have this count regardless of the split directions,
the symplectic space restricts on the compact group to
the defining unitary space plus its dual. The two lists
of nonzero weights in the full space consist respectively
of two opposite pairs and one opposite pair. This gives
the asserted parity. The real representatives are on
the same rotation circle by R3. For the exceptional
line $a_\alpha=1$ since the long root is twice the
axis character and the split compact scalar is a sign.
Thus each endpoint is a separate orbit.

At a real representative choose coordinates $(u,w)$
in the volume plane in which the rotation has weights
$1,-1$, and write $\lambda_u,\lambda_w$ for the multipliers
around $u=0,w=0$ on the open system. On the plane
with both entries nonzero the pullback is a rank-one
system with
$$
 \lambda_u\lambda_w=\exp(2\pi i\tau)=-1,\qquad
 \lambda_u/\lambda_w=\sigma(\exp(2\pi k)).
                                                                    \tag{K20}
$$
These are the simultaneous scaling and rotation loops.
More precisely, rotating through $\pi$ and compensating
by the inverse scalar traces a negative loop in $w$
and gives
$$
                  \lambda_w^{-1}=\sigma(r)e^{-i\pi\tau}.
                                                                    \tag{K21}
$$
For the opposite compensation the positive loop in $u$
gives $\lambda_u=\sigma(r)e^{i\pi\tau}$. Hence for
period $2\pi$ both multipliers are nontrivial. In the
exceptional case $\sigma(\exp(2\pi k))=-1$ and they
are $1,-1$ in some order. There is a unique endpoint
across which the system extends. This uses the actual
value $\sigma(r)=i$ or $-i$. For example at $w=0$
the test is $\sigma(r)=e^{i\pi\tau}$, precisely the
condition for extending to $T_+ C$ with differential
$\tau$ on this circle. The two values are interchanged
at the other endpoint. Conversely an endpoint system
extends along the affine complement of the other
endpoint with a unique open character by the same
intersection test and $T_+=T$. The extension has
finite monodromy and is equivariant, by extending
over the trivial puncture or using this character.
This pairs each such open label $h$ with an endpoint
label $l$.

## S3. The ordinary nonintegral lines

Let $T_\alpha$ denote the map from the first symbol space
to the second furnished by S1. In the complex case the
two fibre positions are interchanged, with the **same**
paper label. In the real case of period $2\pi$ the
open position goes to the open position, also with
the same label. All these coefficients are one.

Indeed in the complex case a point contributes to an
opposite open position by a point, and the open position
contributes to the opposite point by an affine line.
The factors in S1 give one in both cases. The only
other possible contribution is from the open position
to the open position. The input affine chart loses
one point, and the determinant condition makes the
scalar have a simple pole at that point in a regular
frame along the chart. The system on the affine chart
in that frame is constant, so the punctured chart
has a nontrivial multiplier and gives zero by R5.
For the nonzero terms use representatives with the
opposite marked lines and the common Cartan. At the
fixed first line the two right torus coordinates are
related by $s$ as in S1. Before the last integral
shift the outgoing character on this Cartan is the
same $\sigma$. The affine top class gives no sign.
The shift by $\alpha$ at the opposite line subtracts
$\xi\alpha$ on the original Cartan. This is exactly
(K12). The imaginary terms stay fixed and $p_y$
loses the restriction of $\xi\alpha$ when a positive
pair is broken, or gains that of $-\xi\alpha$ when
a pair is formed.

For a real input of the ordinary period there are no
endpoints with a label. At an open output the determinant
condition gives an affine line punctured at the two
eigenlines. The multipliers there are those of (K20)
with neither trivial, and the multiplier at infinity
is $-1$. Its only compact cohomology is one-dimensional
in degree one and weight one. In fact degree zero
vanishes by noncompactness, degree two by orientation
and absence of invariants. The compact Euler number is
$-1$ by cutting the thrice punctured sphere into cells,
since on each cell a local system is constant. For the
weight take the finite cyclic cover of the punctured line
killing the multipliers. It is algebraic, obtained by
extracting a common root of a product of powers of the
two linear coordinates. Complete it at each missing
point. Locally extracting a root of the unit gives
branches with parameter the requisite root of the
uniformizer, by dividing both exponents by their gcd.
This is a smooth projective curve, equivalently the
normalization of the projective closure. Finiteness
of this normalization also follows by bounding the
integral elements in the dual of a free basis of
integral elements under the nondegenerate field trace
on each affine coordinate line. The selected character
does not occur in the functions on the added points
since it is nontrivial on every inertia group. H5 and
H1 now give weight one. With S1 the total contribution
is one. The graded transport used here and below is
(K8). On a punctured-line piece one can lift the
ratio of the two coordinates by a root to the rotation
torus and the remaining scalar by another root to the
right torus. These are finite étale power covers there.
On the affine unipotent pieces the lift uses the
translation and the same scalar rule.

It remains to compute the character for an element
exchanging the eigenlines. Take the output at the
opposite real choice $m y$ and the input at $y$.
An element of the open compact Cartan fixes this
opposite pair of lines. Use its compensating frame
coordinates as in S1. On the affine test the input
line $y$ is fixed. An element of $T_+$ acts on the
test by the identity and on the coefficient by its
value at this line. An exchanging element acts by an
involution on the affine test with this unique fixed
point and exchanges the two punctures. Its action
on compact degree one is **minus** its value on the
fixed fibre. To prove the sign divide by that scalar.
The square acts trivially since it acts trivially at
one point on the connected rank-one system. On the
free part the two eigensystems of the two-sheet push
to the quotient have equal rank and hence equal compact
Euler number by a cell decomposition. The fixed point
contributes one to the alternating trace. Only degree
one occurs, proving the sign. Therefore before the
last shift the character read on the original physical
Cartan is $\sigma\otimes a_\alpha$. The shift subtracts
$\xi\alpha$ and cancels exactly this sign. Formula
(K12) is unchanged because a real root contributes
to neither imaginary correction nor determinant.
This proves the claim without dropping an inverting
component.

## S4. The twice-covered rotation

In the paired case of S2 use $l',h'$ for the symbols
with the same paper labels in $R'$. The endpoint is
now on the opposite line, and these two labels are
again paired. The matrix is
$$
 T_\alpha l=h'-v^{-1}l',\qquad
 T_\alpha h=(1-v^{-2})l'+v^{-1}h'.                              \tag{K22}
$$
Here is the complete calculation. At an endpoint input
the first line is fixed, and gives one point for each
output except that same line. This gives the first
column. For an open input assume the system extends
over $w=0$. At output $u=0$ the determinant fixes the
nonzero coordinate $u$ of the input, and the varying
$w\ne0$ has trivial multiplier. This gives
$(-v)^{-2}(v^2-1)$. At output $w=0$ the varying
coordinate has nontrivial multiplier, giving zero.
At an open output the affine line is punctured twice
as in S3, but now one puncture has trivial multiplier.
Filling that puncture gives a punctured line with
nontrivial monodromy and zero compact cohomology.
Thus the sole contribution is from the filled point
in compact degree one, weight zero. It gives
$(-v)^{-1}(-1)=v^{-1}$. Interchanging $u,w$ proves
the other case.

On the opposite endpoint the common Cartan character
before the shift is unchanged by the determinant
identification, as in S3. The shift subtracts
$\xi\alpha$, exactly the change of $\delta_R$ at a
noncompact imaginary root, and $p_y$ is unchanged.
On the open orbit $a_\alpha=1$ so there is no exchange
sign and the original character at the opposite real
choice is unchanged. In the terms joining the two
orbits the common $T_+=T$ centralizes the triple, so
the comparison is by the same restriction, with
the partial torus value fixed. In the original eigenbasis with the
old endpoint $w=0$, the old differential on $D$ is
$\tau$, and the new one on the **same** $D$ is
$\tau-2$ by subtracting the physical root. They
give the same value at angle $\pi$. Thus (K21)
again pairs the new open character with precisely
the opposite endpoint. This verifies the characters
in both columns. In particular the two matrices for
the consecutive reverse changes are inverse by
multiplication. Together with S1–S3 this proves the
bar-compatible change for all nonintegral roots in
the ten rows.
