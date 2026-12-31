# Sommers's value on a good-parity partition

[Counting v4, Remark 2.22](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=12) · [Sommers, §§2–4](https://arxiv.org/pdf/math/0104162) · [#844](https://github.com/jiajunma/unipotentrepn/issues/844) · [#842](https://github.com/jiajunma/unipotentrepn/issues/842) · [Dimensions of flags, O1–O4](../joseph/orbits.md)

Types here are those of the **dual Lie algebra** in the
application. Work over $\mathbf C$. Take $G=\operatorname{Sp}(V)$
in C and $\operatorname{SO}(V)$ in B and D. The form on $V$ has
symmetry sign $\epsilon=-1,+1$ respectively. A good partition
has only even rows in C and only odd rows in B,D. Rows include
repetitions. In a subset of lengths each length occurs only
once. Write $x$ for a nilpotent skew endomorphism of partition
$\lambda$ and $A_x=G_x/G_x^\circ$.

## P1. The primitive spaces

For every positive integer $l$ put
$$
 U_l=\ker x^l/(\ker x^{l-1}+x\ker x^{l+1}),\qquad
        B_l(u,v)=(u,x^{l-1}v).
$$
The denominator pairs to zero by skewness and the kernel
conditions. The symmetry is $\epsilon(-1)^{l-1}$. To see
nondegeneracy, orthogonality to the whole kernel means
$x^{l-1}u\in(\ker x^l)^\perp=\operatorname{im}x^l$.
Writing $x^{l-1}u=x^l w$ gives $x^{l+1}w=0$ and
$u-xw\in\ker x^{l-1}$. A Jordan string contributes
one dimension precisely when it has length $l$. Hence
$\dim U_l=m_l$, the multiplicity of $l$.

For use also on the dual partitions, here is a choice of
orthogonal string coordinates without assuming good parity.
Start with a largest length $l$ and lift $U_l$ to $V$.
Its strings form a nondegenerate space since the pairing
of the $i,j$ levels, numbered from zero, is zero for
$i+j\ge l$ and is $(-1)^i B_l$ for $i+j=l-1$.
One can make all earlier pairings zero. Write
$(u,x^{l-1-r}v)=B_l(u,D_r v)$ on the chosen lifts, with
$D_0=1$. Skewness gives $D_r^\dagger=(-1)^r D_r$ for
the $B_l$ adjoint. For $r=1,\ldots,l-1$ change a lift
$u$ to $u-\tfrac12 x^r D_r u$, using the current lifts.
This preserves the already normalized entries. In the
new $D_r$ the two cross terms subtract
$\tfrac12((-1)^rD_r^\dagger+D_r)$, killing it.
The remaining term has too high a power. Continue on
the stable orthogonal complement, since skewness
preserves it. Thus
$$
                 V=\bigoplus_{l} U_l\otimes L_l,
$$
where $L_l$ is one string with this antidiagonal form.
Its level $i$ has degree $2i+1-l$. Multiplying each
level by $t^{2i+1-l}$ gives an isometry $h(t)$ of
determinant one with $h(t)xh(t)^{-1}=t^2 x$.
These arguments give the form restrictions on partitions
in each type. Conversely take the indicated tensor forms,
using a nondegenerate alternating multiplicity space
exactly when that dimension is even and the prescribed
symmetry negative. Over $\mathbf C$ all forms of each
given symmetry and dimension are isometric by splitting
nondegenerate lines or symplectic planes. This gives a
single orbit for the full isometry group. In orthogonal
type an odd length allows an isometry of determinant
$-1$ commuting with $x$ by reflection on that multiplicity
space. Then the special orthogonal orbit is the same.
Neither a choice between two very even orbits nor a
choice of their names changes the dimension formulas.

## P2. The group before taking any central quotient

The action of $G_x$ on the $U_l$ is a homomorphism to
the product of their isometry groups. The determinant
of its lift by the tensor decomposition is
$\prod_l(\det g_l)^l$. This already gives a section
on the subgroup satisfying the determinant condition.
To see that this describes the whole component group,
a string map from length $l$ to length $k$ commuting
with $x$ sends its initial vector to levels
$j\ge\max(0,k-l)$. Its terms under conjugation by $h(t)$
have degrees $2j+l-k\ge0$. Only $k=l,j=0$ survives at
zero. Hence the limiting map is the indicated lift of
the primitive-space action. It is invertible, isometric
and has the original determinant. In the kernel this
algebraic path ends at the identity, so the kernel is
connected. It also shows the determinant formula for
every centralizing isometry.

In good parity all nonzero multiplicity spaces are
symmetric. Their special orthogonal groups are connected,
including the trivial groups of dimensions zero and one.
Indeed any isometry is a product of reflections in
nonisotropic vectors. To fix one nonisotropic vector,
reflect its image to that vector using their difference
if nonisotropic. Otherwise use their sum to reach its
negative, then reflect once more. Induct on the
orthogonal complement. The nonisotropic vectors form
an irreducible open set, so products of two reflections
belong to the identity component by varying both vectors
and allowing them to coincide. This proves the assertion.
The section and the connected kernel now give
$$
 A_x=
 \begin{cases}
   \mathbf F_2^{\,\{l:m_l>0\}} & C,\\
   \{(b_l):\sum b_l=0\} & B,D,
 \end{cases}
 \qquad (-1)^{b_l}=\det(g_l).
$$
Here addition is symmetric difference. A marked subset
$X$ is represented by minus one on one nonisotropic
multiplicity line for each marked length and plus one
elsewhere. In B,D only the combined even product is
required to lie in $G$. The scalar $-1$ when present
has bits $m_l\bmod 2$. We have kept this element in
the actual component calculation.

## P3. The fibre dimension to be calculated

Use the classical prescription for the dual in Sommers
§3, **within the same Lie algebra**. In a general linear
factor transpose the input partition. In a factor of
type $X=B,C,D$ transpose and take the $X$-collapse,
the greatest admissible partition dominated by that
transpose. General linear centers contribute no roots.
This specifies the dual used in §4 before any calculation
of its flag dimension. For a semisimple $s\in G_x$,
let $\mathfrak l$ be its Lie centralizer, apply this
prescription to $x$ in its factors, and call the result
$y$. The value to calculate is
$$
       \frac{\dim\mathfrak l^y-\operatorname{rank}\mathfrak l}{2}.
                                                               \tag{S}
$$
Every such $s$ belongs to a Cartan torus. Concretely
pair its reciprocal eigenvalues and split the $1,-1$
spaces into hyperbolic planes and at most one remaining
line. The minus space has even dimension by symplectic
nondegeneracy or the orthogonal determinant, so only
the plus space may have a remaining line. This gives a
torus of the original rank inside the centralizer.
Thus (S) equals the expression in Sommers §4 by orbit
dimension. It is exactly the dimension of the Springer
fibre by O4 since $2N=\dim\mathfrak l-\operatorname{rank}
\mathfrak l$ and the orbit has dimension
$\dim\mathfrak l-\dim\mathfrak l^y$. The formula adds
over factors. A central torus contributes zero.

If $y$ has row partition $\rho$ and column lengths $q_j$,
the centralizer dimension on the general linear algebra
is $\sum q_j^2$, since the two strings of lengths $i,j$
have intertwiner dimension $\min(i,j)$, counting a unit
for each common column. In an isometry algebra it is
$$
       \tfrac12\left(\sum q_j^2-\epsilon\,o(\rho)\right),
       \qquad o(\rho)=\#\{\text{odd rows of }\rho\}.
                                                               \tag{D}
$$
Indeed the skew subspace is the negative eigenspace of
adjoint on all intertwiners. Off-diagonal lengths pair
off, giving trace zero. In a length $l$ block the space
is $\operatorname{End}(U_l)\otimes
\langle 1,y,\ldots,y^{l-1}\rangle$. The trace of taking
adjoints on the first factor is $\epsilon(-1)^{l-1}m_l$,
identifying endomorphisms with two tensors and using
the symmetry sign times the flip. Here $m_l$ refers
to $\rho$. The second trace is the alternating sum of
$l$ terms beginning with one. Thus only odd lengths
contribute and their total trace is $\epsilon o(\rho)$.

## P4. The only collapse needed

Write $\mu=(\mu_1,\ldots)$ for a good input partition of
size $m$, and $h=\mu^t$ for the heights, in decreasing
order. The multiplicity of height $i$ is
$\mu_i-\mu_{i+1}$ with zero padding. In C all these
multiplicities are even. In B they are even except at
the number of rows, an odd height. Thus $h$ is already
admissible in the respective type.

In D handle the empty partition separately by leaving
it empty. Otherwise the number of rows is even. Hence
the largest height is even and occurs an odd number
of times. All other heights occur an even number of
times. List the positions of even heights from left
to right, adjoining one final position with height
zero. Pair successive positions, first with second
and so on. For a pair $p<q$ with $a=h_p,b=h_q$ leave
it if $a=b$, and otherwise replace
$$
                         a,b\ \longmapsto\ a-1,b+1 .
$$
All intervening heights are odd and between these
new bounds. At the boundary between pairs an earlier
change only increases the earlier end or decreases
the later start. Thus the new list $\rho$ is decreasing
in the weak sense and all its remaining even parts
are paired. It is dominated by $h$, losing one on the
prefixes ending at $p,\ldots,q-1$ for each changed
pair.

Suppose an admissible list $\theta$ dominated by $h$
has equality with $h$ at such a prefix of length $i$.
Then $\theta_i\ge h_i$ and
$\theta_{i+1}\le h_{i+1}$ by the neighbouring bounds.
An equal even value on both sides of the cut would
force $h_i=h_{i+1}$ equal to that even value, impossible
within this changed interval. Hence positive even
parts in the prefix of $\theta$ occur in pairs. Zeros
do not occur there since $h_i>0$. The parity of its
sum is $i$ modulo two. But the prefix of $h$ has an
odd number of even parts, a contradiction. Every such
bound must therefore be strict, proving $\theta\le\rho$
in dominance. This proves precisely the D-collapse.

For any list $\rho$ the sum of the squared column
lengths equals $\sum_i(2i-1)\rho_i$ by summing successive
odd numbers within each column. Each changed pair adds
$2(q-p)$ to this sum and adds two to $o(\rho)$.
Every odd height of $h$ lies strictly between the
positions of one changed pair. Indeed the number of
even heights preceding it is odd by the multiplicities
above, and an equal pair could have no odd height in
between. Thus $\sum(q-p-1)=o(h)$ over the changed
pairs. Consequently for the D-collapse
$$
          \sum_j (\rho^t_j)^2-o(\rho)
                =\sum_i\mu_i^2-o(h)+2o(h)
                =\sum_i\mu_i^2+o(h).
                                                               \tag{4}
$$
This also holds for the empty list.

## P5. From the flag dimension to row sums

Let $F_X(\mu)$ denote the dimension (S) on the dual of
the input in a single factor. The unreduced general
linear calculation gives
$F_A(\mu)=\tfrac12(\sum\mu_i^2-m)$ by P3.
For C and D the rank is $m/2$. By (D) in C and
(4) in D the answer is
$(\sum\mu_i^2+o(h)-m)/4$.
In B the rank is $(m-1)/2$, giving
$(\sum\mu_i^2-o(h)-m+1)/4$. An individual column
of height $j$ has $\lceil j/2\rceil$ odd-indexed
boxes and $\lfloor j/2\rfloor$ even-indexed boxes.
Thus $o(h)=\sum_{i\ {\rm odd}}\mu_i-
\sum_{i\ {\rm even}}\mu_i$. We have proved
$$
 \begin{aligned}
 F_C(\mu)=F_D(\mu)
   &=\tfrac14\sum_i\mu_i^2-\tfrac12\sum_{i\ {\rm even}}\mu_i,\\
 F_B(\mu)
   &=\tfrac14\sum_i\mu_i^2-\tfrac12\sum_{i\ {\rm odd}}\mu_i
                                              +\tfrac14 .
 \end{aligned}                                                \tag{5}
$$
The first line means the same expression on the two
respective good-parity domains. It gives zero on the
empty list, and in D on the two one-dimensional rows
of a torus. B of size one contributes zero. C of
rank one is covered by the uncollapsed computation.
There is no B constant on an absent factor.

## P6. Independence of the semisimple lift

Fix a semisimple $s$ representing the marked subset
$X$ of P2. Its eigenspaces are stable by $x$. Invariance
of the form pairs the eigenspaces at $z,z^{-1}$ perfectly
and annihilates all other pairs. The Jordan lists of
$x$ on a reciprocal pair with $z\ne\pm1$ agree since
the operators are negative transposes. Their joint
centralizer of $s$ in the isometry Lie algebra is one
general linear algebra, acting on the second eigenspace
by the negative transpose. On the minus and plus
spaces the factors are the isometry Lie algebras.
There are no further terms since commuting with $s$
preserves each eigenspace.

Let $\lambda^-,\lambda^+$ be the two sign lists and
$\gamma_z$ the list on one member of each other pair.
The primitive-space construction respects the eigenspace
sum. Each reciprocal pair contributes determinant one
on it. Hence the multiplicity of $l$ in $\lambda^-$
has parity $b_l$ of P2. In orthogonal type
$\lambda^-$ has even size and gives type D when
nonempty, while $\lambda^+$ has the parity of the
ambient dimension. In symplectic type both have even
size and give type C. Use P3–P5. The total value is
$$
        F_-(\lambda^-)+F_+(\lambda^+)+
                           \sum_{\{z,z^{-1}\}}F_A(\gamma_z)
$$
with the sum over the nonsign pairs. Symbols $F_-,F_+$
use the types just determined.

Inserting two copies of length $l$ in either sign list
changes its value by $(l^2-l)/2$. Indeed insert adjacent
copies in order. All subsequent positions shift by two
and exactly one inserted row is at a selected index.
This identity holds even when the old list is empty
in C or D. A B list always has odd positive size.
The change is also the contribution of one such row
in $F_A$. Thus move every equal pair from the minus
list into the plus list, leaving exactly one row at
each marked length in the minus list. Insert both
copies of every nonsign row into the plus list and
drop the general linear summands. None of these
operations changes the value. The remaining lists
are precisely $\nu$ of marked lengths and the
complementary multiset $\eta=\lambda\setminus\nu$.
Conjugating $x$ simply transports the whole construction.
We obtain the well-defined value
$$
                     \widetilde b_X=F_-(\nu)+F_+(\eta)
$$
with the types and normalizations of (5). This proves
the split formula on the original group, including
the identity mark. Replacing $s$ by a central scalar
multiple cannot change (S), since its Lie centralizer
and the element to be dualized stay the same.
