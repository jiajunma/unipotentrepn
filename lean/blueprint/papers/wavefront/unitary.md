# The actual real wavefront orbit at good unitary parity

[Counting v4, Theorem 7.5](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=51) · [The two limits](weyl.md) · [No smaller maximal component](dimension.md) · [The positive realization](../counting/positive.md) · [#765](https://github.com/jiajunma/unipotentrepn/issues/765)

We prove the wavefront assertion and identify the map in
(7.12). Use the Hom oscillator and the actual compact-finite
pairs of [H1–H5](../counting/unitary.md). A row of the
graded diagram has the sign of its **generator**. A real
orbit in the imaginary dual is labelled by primitive
Hermitian forms. We will show that in these conventions
the two lists agree. No equality between associated and
wavefront cycles is taken as input.

## F1. Reading a real orbit from an injection

Read the imaginary dual by
$A\mapsto\operatorname{tr}(R A)$ for self-adjoint $R$
as in [A5](../counting/type-a.md#a5-comparison-with-real-nilpotent-orbits).
We take Hermitian forms linear in the first variable.
Conjugating a form from the second-variable convention
of A5 leaves each real diagonal value and the adjoint
matrix unchanged. For $T$ in the injective locus of E3,
let $B=T^*/\sqrt2:V\to W$. Under this real convention
$i\mu(T)$ and $i\nu(T)$ correspond to
$$
              R=B^*B,\qquad S_0=BB^*.                          \tag{F1}
$$
Indeed multiplication by $i$ converts the imaginary
part of the trace in (E5) to that trace. The map $B$
is onto. Its kernel is $\ker R$, and
$$
   (Bv,Bw)_W=(v,Rw)_V,\qquad BR=S_0 B.                         \tag{F2}
$$
Thus the smaller operator and space are exactly the
induced operator on $V/\ker R$ with the form in (F2).
Conversely for self-adjoint $R$ of rank $n$ this form
on the quotient is nondegenerate and defined on both
slots. Any isometry to $W$ yields such a $B$ and
$T=\sqrt2 B^*$ by composition with the quotient map.
It realizes both equations. Nilpotence of either
operator implies that of the other by
$R^{j+1}=B^* S_0^j B$ and (F2).

For a nilpotent use the mutually orthogonal chains of
A5. A length-$j$ generator $v$ with primitive entry
$(v,R^{j-1}v)=\pm1$ for $j\ge2$ descends to $Bv$ of
length $j-1$, with
$$
        (Bv,S_0^{j-2}Bv)_W=(v,R^{j-1}v)_V .
$$
The whole shortened chain has this antidiagonal,
and different chains remain perpendicular by (F2).
Length one disappears. Conversely a specified smaller
orbit determines all the longer rows of a possible
large point by lengthening each row by one, keeping
its sign. The required number of length-one rows is
$k-\dim\ker S_0$, and the remaining two inertia
indices of $V$ force their signs. If those counts
are possible, constructing the large chains and then
using the converse of (F2) realizes this point.

In particular for a small nilpotent orbit $\mathcal S$,
$\mu(\nu^{-1}(\mathcal S)\cap\mathcal X^\times)$ is
empty or is a **single** large orbit $\mathcal O$.
We suppress $i$ in real frequency coordinates. Each
point of $\mathcal O$ has as preimage the full torsor
of E3. On the histories of H5 the nonempty case always
holds, since the list of signs at the preceding stage
is exactly the shortening of the current one. This last
statement is a comparison of lists. We will see by
induction below that the smaller wavefront coefficient
indeed has those signs.

## F2. Symplectic reduction as an equality of densities

In the nonempty case of F1 let the dimension of
$\mathcal S$ be $2d_H$. Take $l=n^2$ and $m=nN$.
The following identity uses the actual Haar normalization
of D1 and E7. For any compact smooth $b$ on
$\mathcal X^\times$ put $\nu_*(b\,dT)=w\,d\eta$ as
in E7. Then
$$
 (2\pi)^{l-m}\int_{\mathcal S} w\,d\beta_{\mathcal S}
   =\int_{\mathcal O}
       \left(\int_{H_{\rm mat}} b(T_\xi h)\,dh\right)
                                        d\beta_{\mathcal O}(\xi),
           \qquad \mu(T_\xi)=\xi .                             \tag{F3}
$$
Here $H_{\rm mat}$ is the ordinary matrix group of $W$.
This is an integration formula for densities. We give
its determinant proof, including the case of nontrivial
stabilizer on the smaller orbit.

At $T$ put
$$
   L=\{-TY:Y\in\mathfrak h\},\qquad
   K=\{AT:A\in\mathfrak g\}.
$$
Here $K$ denotes a tangent space, unrelated to compact
subgroups. We have $K=\ker d\nu=L^\perp$ for $\Omega$.
For the first equality E3 gives both a submersion and
transitivity on its fibres. Explicitly the differential
of the orbit map has constant rank by translation.
Its image cannot cover the fibre if this rank is
smaller than the fibre dimension, by countably many
constant rank charts of measure zero. The second
equality follows from (E5). Similarly $\ker d\mu=L$
by the differential formula and double perpendicular.
Set $D=K\cap L$. Equivariance implies
$$
 d\mu(K)=T_\xi\mathcal O,\quad
 d\nu(L)=T_\eta\mathcal S,\quad
 T_T\nu^{-1}(\mathcal S)=K+L,\qquad \eta=\nu(T).
$$
The restrictions of $\Omega$ to $K,L$ pull back the
Kirillov forms of $\mathcal O$ and the **negative** of
that of $\mathcal S$, respectively. Indeed evaluate
$d\mu_A$ on the vector of $A'$ and differentiate the
coadjoint action to get $\xi([A,A'])$. For $\nu$ the
Hamiltonian has the opposite sign by (E5). In particular
$\dim D=l-2d_H$ since $\mathfrak h\to L$ is injective.
It follows that
$$
              \tfrac12\dim\mathcal O=m-l+d_H.                  \tag{F4}
$$

Choose an ordered basis $D_0,L_1$ of $L$ with $D_0$
a basis of $D$, giving volume one in the tangent Haar
density of the small matrix group. Complete $D_0$ in
$K$ with $K_1$. Add a list $D'$ pairing dually with
$D_0$ in $\Omega$ to obtain a basis of $\mathcal X$.
This is possible since $(K+L)^\perp=D$. Let $p_L,p_K$
be the absolute divided top powers of $\Omega$ on
$L_1,K_1$. The ambient volume on
$(D_0,L_1,K_1,D')$ is $p_L p_K$, since every $D_0$
must pair with $D'$ and the middle lists are orthogonal.
The volume of $d\nu(L_1,D')$ in $d\eta$ is $p_L^2$.
Indeed pair with the Haar basis $D_0,L_1$ and use
$d\nu_Y=-\Omega(-TY,\cdot)$. The $D_0,D'$ block has
absolute determinant one, $D_0,L_1$ pairs to zero,
and the alternating matrix on $L_1$ has determinant
$p_L^2$ by a symplectic basis change.

Thus on the kernel basis $(D_0,K_1)$ the fibre
density $dT/d\eta$ has value $p_K/p_L$. Multiplying
by $d\beta_{\mathcal S}$ on the base directions
$d\nu(L_1)$ gives $(2\pi)^{-d_H}p_K$ on the tangent
of the inverse image. The further factor
$(2\pi)^{l-m}$ gives precisely
$(2\pi)^{-\dim\mathcal O/2}p_K$ by (F4).
This is the product of Haar on $(D_0,L_1)$ and
$d\beta_{\mathcal O}$ on $d\mu(K_1)$. The sign of
a right inverse parametrization of the fibre has no
effect on absolute densities. All empty determinants
here are one. Submersion charts for $\nu$ and the
bundle charts of E3 for $\mu$ now give (F3) by
ordinary change of variables and a partition of unity.
To include supports approaching other orbits, apply
the equality first to nonnegative functions on the
stratum by exhaustion. Both sides are finite for
compactly supported ambient tests, by L5 applied to
the smooth pushforward and the compactly supported
integrated function on the rank stratum. Alternatively
dominate by a nonnegative compact bump. This proves
(F3) for the required tests. If F1 has empty image,
$w$ vanishes on $\mathcal S$ by the submersion charts.

## F3. The leading measure at every step

Let the column list of the specified large complex
orbit be $(k,c_2,\ldots,c_a)$. Its rank is $n=N-k$.
The preceding list is $(c_2,\ldots,c_a)$, including
the empty list. Both parameters are good with the
bits $n,N\bmod 2$ on $G,H$ respectively, by H5.
Each preceding width is at most the next, including
equality. The histories of the positive construction
use the one-dimensional seed on the specified ordinary
or covered zero space. By (UT3)–(UT6) and the
[positive quotient argument](../counting/positive.md)
the resulting Hilbert representations are nonzero with
the simple compact-finite pairs of H5. They have the
invariant central parameters consisting of the lists
$\rho_{c_j}$ and their annihilators have the
corresponding complex upper bounds. The same steps
supply the dense test spaces and the estimates used
in D1. Thus P8 and E7 apply to these **actual**
actions.

The exponents in (E14) are equal. Indeed P8 fixes
them as the half dimensions of the two specified
complex orbits. For a complex linear nilpotent the
centralizer dimension is the sum of squares of its
columns. A map of one Jordan string into another
commuting with the operator is given by the image
of its generator killed by the source length power,
a space of dimension the minimum of the two lengths.
Sum over ordered pairs of strings by counting their
common columns. Real dimensions on the real form
equal these complex orbit dimensions by L1.
Subtracting the two half dimensions gives
$$
          d_G-d_H=(N^2-n^2-k^2)/2=nk=m-l.                     \tag{F5}
$$
This also agrees with the independent determinant
calculation (F4).

At the seed the trace is one on the identity, with
coefficient one at zero by (T3). Assume the preceding
character has exactly the real orbit with its generator
signs in the primitive convention of F1, of coefficient
one. For every large symbol $f$ of E4, combine the two
limits of (E14) by (F5). Apply (F3) to $b_0$ of (E8).
The inner integral is $f(\xi)$ by the normalization of
$\psi$ on the support. F1 and the history rule give
the indicated single $\mathcal O$ on the right.
Consequently
$$
       \sum_O c_O\int_O f\,d\beta_O
                        =\int_{\mathcal O} f\,d\beta_{\mathcal O}.
                                                                  \tag{F6}
$$
All possible terms on the left are supported in the
open rank-at-least-$n$ test region as orbit measures,
since every top orbit has exactly rank $n$ by P8.
They are disjoint smooth orbits with nonzero canonical
measures. Equality on all compact tests in this region
determines each coefficient, by restriction of measures
to the individual locally closed orbits. This proves
the induction with coefficient **one**. It proves also
the zero orbit assertion for a single column, where
$n=0$. By (P11) and T7 the entire wavefront set is
the closure of the single orbit, including the origin.
The dimension step is needed here even though the
leading measure itself is already determined by (F6).

## F4. Independence of the character test on a simple pair

We record why the result on these concrete unitary
actions determines the distribution test for any
given action as in T2 with the same simple pair.
We need only finite compact matrix entries. The
argument works for the real classical groups used
here with the entire compact group and finite covers.

Choose a real invariant form positive on the noncompact
Cartan summand and negative on the compact summand,
orthogonalizing them. Use the Killing form on the
derived algebra, and a compact-invariant metric with
the two indicated signs on the centre, where the
component action preserves the splitting. Choose
orthonormal lists $Y_j,X_i$ in this order with the
signs removed. The word
$C=\sum Y_j^2-\sum X_i^2$ is central by invariance
of the dual tensor and fixed by all components. It
acts by a scalar on the simple pair by the finite-type
eigenvector argument of T1. Write $U$ for a given
action in the Hilbert norm of T2.

For a Lie letter $Y$ the form
$$
       (dU(Y)v,w)+(v,dU(Y)w)
$$
on smooth vectors is bounded by $C_Y\|v\|\,\|w\|$.
It is zero for a unitary action. In the weighted
model differentiate the simultaneous right translations
in the ambient integral after changing the group
variable. The derivative of the translated weight
is bounded by a constant times the weight by T2.
Dominated convergence follows from the same comparison
on a fixed compact interval of translations. Taking
one vector equal to $dU(Y_j)v$ and summing, then using
$C$, gives
$$
        \sum_j\|dU(Y_j)v\|^2
        \le C_1\left(\|v\|^2+\sum_i\|dU(X_i)v\|^2\right)       \tag{F7}
$$
on compact-finite vectors. Indeed the mixed bound is
absorbed by half the left side plus a constant times
$\|v\|^2$, and $-\sum dU(Y_j)^2=-dU(C)-\sum dU(X_i)^2$.

On any finite compact span let $R$ bound the square
root of the compact Casimir $-\sum dU(X_i)^2$.
All words of length $j$ on it occur in a quotient of
its tensor product with $j$ copies of the finite
adjoint module. The compact bound there is $R+jC_2$.
To verify this take the norm of the column of all
compact derivatives and apply the triangle inequality
to the sums of the operators on the separate factors.
Use invariant metrics and exact compact splitting to
pass to a quotient. Thus (F7) and the compact bound
give for unit Lie letters an iterated estimate
$$
   \|dU(Z_1)\cdots dU(Z_j)v\|
       \le C_3^j (1+R+j)^j\|v\|
       \le e^{1+R}(e C_3)^j j!\,\|v\|.
$$
Here $j\ge1$, using the integral lower bound on
$\log(j!)$. For the Taylor remainder at $g\exp Z$
apply the same bound at order $j$ times the local
operator bound along $g\exp(sZ)$ and $\|Z\|^j/j!$.
This proves real analyticity of the orbit map of
each compact-finite vector in these charts.

Identify the two pairs. For any fixed compact-finite
$v$ and finite isotype projection $P_E$, the functions
$g\mapsto P_E U(g)v$ in the same finite-dimensional
space have identical Taylor series at one, since
the infinitesimal action agrees. They coincide on
the identity component by continuation through
overlapping analytic charts and on each translate
by a compact element by the full compact action.
These translates cover the group. Traces on compact
bifinite tests coincide by finite rank, and therefore
all character distributions agree by T2. This proves
the independence needed here using only the given
realizations. It asserts no existence theorem for
smooth actions.

## F5. Exhaustion and the map in (7.12)

Fix the good dual diagram, signature and prescribed
ordinary or genuine sector. Every admissible simple
pair in the packet occurs exactly once in H5 by the
algebraic upper bound and the construction at every
graded diagram. F3 and F4 identify its wavefront
orbit by replacing each graded generator sign by
the same primitive sign of A5. Conversely every
real nilpotent orbit in the given complex shape has
such signs, by A5. Use them as graded generator
signs. This is an allowed list by the alternating
signature rule, since each even length contributes
equal counts and each
odd length has its extra entry in the generator sign.
The signature is therefore correct. The resulting
history has exactly this orbit by F3. Equal real
orbits give equal lists, hence the same pair by H5.
Distinct real orbits cannot have the same closure
since their real boundaries have strictly smaller
dimension by L1.

In painting coordinates the construction of H5
takes terminal $r$ on odd rows and terminal $sr$
on even rows for the plus generator. A5's counting
bijection could instead take the all-dot even row
for plus. That convention counts the same lists but
interchanges the even signs relative to this history.
The sign of the actual character follows from
(F1)–(F2) and (E14). This proves (7.12)
and, together with [the count in A5](../counting/type-a.md#a5-comparison-with-real-nilpotent-orbits),
both equalities of (7.11). It includes an empty
signature fibre and the size-zero seed on either
sheet convention.
