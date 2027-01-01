# From flag sections to (4.4) and the two block maps

[Counting v4, C-6.14 and C-6.16](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [#760](https://github.com/jiajunma/unipotentrepn/issues/760) · [Compact Cartan](compact.md) · [Families](families.md)

There is a chamber convention to fix before comparing
individual parameters. In (3.3) the sign of a nonintegral
pairing is unrestricted. One cannot apply a construction
requiring the **real** positive chamber at every such
point with the original positive roots and no change
of labels. For instance on reversing a noncompact simple
imaginary letter of nonintegral pairing, (4.2) changes
by the full negative root. This follows by subtracting
the two half sums. The same Cartan character could not
have both differentials. And at a genuine long root
the change can mix two standard classes by (K22).
This distinction affects the use of (4.4) to label a
basis if the chamber is allowed to change silently.

We keep the marking of (4.2) and use the pair standard
with the submodule convention. It is normalized induction
from the centralizer of the positive split part of the
Cartan, with the inducing pair of Z1–Z2 on that centralizer,
including the split character. At a strictly dominant
real marking take the radical on which the real
continuous parameter is weakly negative. In transport
to (3.3) use the same marked chamber as specified below.
We prove that this yields the ordinary extension and
its simple submodule. Even to identify the coherent
families uniquely it suffices to make the comparison
at one regular point in the strict real chamber by
C-4.1. Such points exist simultaneously for the three
groups in (6.26).

## Z5. The direction of a complex change

Fix $\gamma=(H,\xi,\Gamma)$ and a regular $q$
as in (3.3), dominant there. Work with physical
roots, relabelling by $\xi$ when needed. Start at
$R=-R_0$. Choose a strictly dominant real point
$\eta$ for $\xi R_0$ and a generic point $a$ of
the split Lie algebra close to the negative split
projection of $\eta$. Use a positive Weyl and
$\theta$-invariant metric to identify real root
coordinates and their dual, so the projection of
a weight to the split part is $(\eta-\theta\eta)/2$.
In this discussion $\eta$ is already in the physical
coordinates. Use $a$ to order the roots nonzero on
the split part, taking $\beta(a)>0$. Order the
imaginary roots by the original **negative** imaginary
system. This defines a full positive system $R^P$,
by a further sufficiently small perturbation along the
compact directions. It lies in a parabolic $P$ with
Levi $L=Z_G(A_s)$, where $A_s$ is the split part of
$H$. Indeed the sum of the strictly positive eigenspaces
of $a$ is its radical and $a$ is real split.
The opposite is $\theta P$ and the common Levi
is the centralizer, including components. For a
strict real marking use $\eta=\xi q$, allowing an
arbitrary small regular perturbation to decide ties
in the split projection. This gives the submodule
normalization above.

A root positive in $\xi R$ whose $\theta$-image is
negative in $\xi R$ is still positive in $R^P$.
Indeed its value against the negative split projection
is strictly positive. This keeps all real roots.
The imaginary signs are unchanged by prescription.
Of two complex positive letters exchanged by $\theta$,
exactly one is made negative in passing to $R^P$.
Thus one can go from the first to the final system
by simple **complex ascents**. Follow a segment
between interior points with generic endpoints,
crossing just one wall at a time. Only roots that
change sign are crossed and each is crossed once.
Its mate has not been and will not be reversed.
At the moment of crossing the letter is simple
and its mate is positive. For each crossed letter
$\beta$ the number $b=\langle\xi q,\beta^\vee\rangle$
is not a positive integer, by its original negative
sign in the paper chamber and (3.3).

## Z6. Sections across one ascent

We prove an isomorphism of actual sections at
such a step. At the fixed Cartan change the Borel
by the simple letter $\beta$ as in Z5, always
using (K12) with the original paper label. The
two flags are over one partial orbit $S$ in the
projection $\pi:Y\to Y_\beta$ forgetting that
letter. The old flag is the point of the projective
line and the new flag is in the affine orbit of R3.
In physical coordinates the twist loses $\beta$.
The flat character loses $\beta|_T$ also, since
the imaginary terms are unchanged and the positive
complex pair is broken in $p_y$.

We describe how to compare the two sheaves of
**ordinary** direct images of sections over the
partial flags. Remove $\overline S\setminus S$
in the partial base. The two direct extensions
of E5 can be restricted to the preimage of this
open without changing global sections. Indeed
each is already ordinary open push of its normal
module and its leading orbit lies in that preimage.
There the two sheaves are supported over the closed
smooth $S$. Locally they are direct sums of normal
derivatives to $S$ on their kernels of the partial
equations. Those kernels give the respective
fibre modules with an extra common factor
$\det N_{S/Y_\beta}$. Here are details ensuring
that the fibre comparison suffices.

A section of the partial group chart trivializes
its flag preimage with fibre the Levi flag line.
The lifted operators of P1 then give the commuting
base derivatives and the line operators with their
scalar twist. The moving parabolic radical is zero
since it lies in each flag radical, and the moving
Levi acts by its constant fibre letters, including
the given scalar on its center. To check this, lift
base derivatives by minus the logarithmic derivative
of the chart section as in P1. Conjugate Levi letters
by that section. They commute with those lifts by
the derivative rule, and together the two lists
generate with the functions because the remaining
parabolic letters act by zero. On the two sides
the central differential is identical since $\beta$
vanishes on the Levi center. Thus after applying
ordinary $\pi_*$ both are modules over the same
ring generated by base functions, derivatives and
the vertical enveloping algebra in this chart,
with the intrinsic change of lifts by Levi operators.

The normal derivative expansion of D1 in the base
variables remains valid with these commuting vertical
operators. Its kernel of equations is obtained by
taking the line sections of the normal kernel
since kernels commute with ordinary push. The
kernel on the total space is the normal determinant
in the base times the orbit module along the line,
by the volume rule in O5 or by first doing normal
extension into the flag bundle over $S$, then
normal extension from this bundle. For the affine
orbit on the line, the first extension includes
ordinary open push across its missing point. This
computation on the bundle can be checked after
pulling $S$ back to $J$, where the line and its
orbit are constant and the modules are translated
by the group. Passage back uses the stabilizer
including all its components. In particular the
kernel after taking sections is the homogeneous
bundle on $S$ associated to the representation
of the partial stabilizer on the indicated fibre
sections times the normal determinant. For the
possibly infinite-dimensional fibres this means
the union over finite group spans. The description
also follows by a flat chart pullback before taking
the kernel and sections, which commutes with the
finite cover equalizer.

An isomorphism on these fibres respecting the
partial stabilizer and the vertical Lie algebra
therefore gives the isomorphism on the direct
images. Indeed on the kernel the group action
gives the tangent compact Lie letters. Their
anchors span the tangent space of $S$. These
letters, functions and the vertical operators
give all tangential operators on the kernel by
solving for a basis, with the normal trace
correction (18) in L5. The common determinant
accounts for that correction. Extend the map
on the kernel by the same normal derivative
monomials on a chart. The commutators show
that it intertwines functions and all generators.
It is unique since the kernel generates. To see
generation after ordinary push, the equations
still act locally nilpotently on each section
by a finite chart cover of the projective
preimage. Hence D1 applies directly on the
partial chart. The maps therefore glue, with
the full group action by uniqueness.

It remains to give the fibre isomorphism. On
the old line point the module of sections is a
Verma module of highest weight $b-1$ for the
positive letter $\beta$. In fact the vertical
scalar on the coroot is $b+1$ and the tangent
determinant of the point subtracts two. Its
generator has $T$-character $\sigma-\beta|_T$,
where $\sigma$ is the old flat character. On
the new affine line the sections are polynomials
in the translation coordinate times the line at
the opposite marked point, by equivariance under
the translations of R3. The positive letter acts
by differentiation up to sign. Indeed its lift
in the compact Lie algebra differs from it by
a parabolic radical letter. The constant vector
is highest, with $T$-character $\sigma-\beta|_T$
by (K12) and coroot weight $b-1$ at this opposite
point. Polynomial degrees give the weights
$b-1-2i$, once each. The map from the first
Verma taking its generator to this vector is
an isomorphism. The coefficient in raising the
$i$-th lowering power is $i(b-i)$, nonzero for
$i>0$ by Z5. This proves injectivity on all
strings and surjectivity by the weight count.
It intertwines the common center. It respects
the full partial stabilizer since that stabilizer
fixes the old point and is its Cartan extended
by a connected unipotent group by F4. On the
Cartan use the generator characters and the
lowering weights. On the unipotent part use the
Lie calculation and exponentiation on finite
spans. This proves the isomorphism of global
pairs across each step, even if the new twist
is no longer antidominant.

## Z7. The real parabolic calculation

At the final system project to the partial flag of
the parabolic in Z5. The orbit of $J$ through
that partial flag is open. Indeed
$\mathfrak g=\mathfrak k+\mathfrak p$, since for
a negative radical letter one can add its transform
under $\theta$ to get a fixed letter. Its full
stabilizer in $J$ is $J_L$. In fact in the matrix
group an element fixed by $\theta$ and preserving
$P$ preserves $\theta P$ too, so centralizes the
grading element. The compact real stabilizer is
$K_L$. For the algebraic statement the stabilizer
is closed under compact adjoint in the matrix
model of F1, using self-adjointness of the split
grading element and including the adjoint action
in that model. Polar decomposition in F1 then
identifies the stabilizer with the compact
complexification of $K_L$, retaining any kernel.
The orbit is affine. It identifies with the
orbit of the semisimple grading element in
the Lie algebra. For closedness of this last
orbit use the tuple proof of F3 with the one
semisimple element. A limit has the same
diagonalizable adjoint with the given eigenvalue
multiplicities and lies in the same involution
eigenspace. In the local decomposition by
the bracket image and the centralizer, the
commuting term must be zero on the derived
algebra. Indeed it is a difference of commuting
semisimple operators, and has eigenvalues the
small differences of the same fixed finite
set, hence all zero. The center is fixed.
Local uniqueness sends the conjugating
bracket coordinate to itself under $\theta$
as in F3. This proves closedness, and the
algebraic orbit identifications use the
same local sections as in Z3.

Over that open orbit the flag bundle is
the bundle with fibre the flags of $L$ and
structure group $J_L$. The given flag
orbit has fibre exactly the closed compact
Cartan orbit of Z1. This follows by using
the stabilizer just computed and the negative
imaginary system. There are no base normal
derivatives. In the chosen ordering no
complex pair has both letters positive,
since $\theta$ negates the splitting
element. Thus (K12) gives precisely
$\Gamma_q|_T-2\rho_n$ on the fibre, also on
the components. The physical scalar is
$$
           \xi q-\rho_I+\rho_{\mathfrak u},\qquad
  \rho_{\mathfrak u}(Z)=\tfrac12
              \operatorname{tr}(\operatorname{ad}Z|_{\mathfrak u})
                  \quad (Z\in\mathfrak l),
$$
where $\mathfrak u$ is the parabolic radical.
The last term is central as a Levi functional
and vanishes on the compact Lie algebra of
the Levi. In the real group its normalizing
character is the positive square root of the
absolute determinant on the real radical and
is one on the entire compact Levi. Thus the
vertical sections are exactly the pair $D$
of Z3 with this infinitesimal central shift
and with the **original** compact action.

Ordinary direct extension allows sections to
be computed on this open base. The same
product calculation as in Z6, now with no
base equations, gives the regular functions
$F:J\to D$ satisfying $F(kl)=l^{-1}F(k)$ for
$l\in J_L$. For the infinite-dimensional
fibre use the equalizer on a finite affine
chart cover after pulling to $J$. Tensoring
with its coordinate ring commutes with this
equalizer, so only finite sums of matrix
coefficients times fibre vectors are involved.
These functions are exactly the compact-finite
section model on $K$ by F1. A Lie letter $Z$
acts at $k$ by decomposing
$$
          \operatorname{Ad}(k^{-1})Z=X+Y+U,\qquad
  X\in\mathfrak k,\quad Y\in\mathfrak l,\quad U\in\mathfrak u.
$$
The compact term is the negative derivative
of $F(k\exp(tX))$ at zero, the last term
vanishes since every flag radical there
contains it, and the middle term acts by
$D(Y)+\rho_{\mathfrak u}(Y)$. These assertions
follow from the horizontal and vertical
action checked in Z6. A change of splitting
by an element of $\mathfrak k_L$ cancels
by the right covariance. Thus the formula
is exactly normalized induction in the left
translation convention of N1. It uses the
compact group including its component and
covering actions. A trivial radical gives
the original pair. This proves the equality
of actual modules
$$
        I_{-R_0}(\gamma,q)
          \simeq \operatorname{Ind}_{P}^{G}D                       \tag{K61}
$$
by composing Z6 along Z5. In particular the
answer for the specified chamber is independent
of every tie choice in Z5. A change to another
order on the same Levi for a calculation of
**classes** can also be made by (I5)–(I6) of
the parabolic chapter.

## Z8. Identifying the two families and C-6.14

At a strictly dominant real point, (K61) has
the split parameter $\xi q|_{\mathfrak a_s}$,
the compact Cartan standard of (K57)–(K59)
with lowest character $\Gamma_q|_T$ by Z4,
and the nonpositive choice of radical on
that split parameter. These are the
submodule standard conventions for $X$ in
(4.4) on the pair. Its unique simple
submodule is $L_{-R_0}(\gamma,q)$ by E5.
The argument constructed the compact Cartan
pair and the induced action, and proved
simplicity, nonduplication and exhaustion
at the regular point. There is no character
independence or globalization hypothesis
in this comparison.

It follows by W1 and regular evaluation that
the two families of (4.4), writing a bar over
the parameter of the simple family, are
$$
             \Psi_\gamma=A_{-R_0} E_\gamma,\qquad
             \Psi_{\bar\gamma}=A_{-R_0} B_\gamma(1).              \tag{K62}
$$
Indeed a strictly dominant real representative
exists in the coset by adding a large positive
multiple of $2\rho_{R_0}$ to a real representative
of the coordinate residues. At this point both
values have just been identified, and C-4.1
gives uniqueness. For existence on the entire
coset use (K48). At **every** regular point of
(3.3) Z5–Z7 give the marked standard at that
point, with the same imaginary system and
the order from a strict real direction in the
marked chamber, and E5 gives its unique simple
submodule. These are exactly the fixed-system
values of (K62). This is also a prescription
for using (4.4) where a real-part chamber
would be different. If one instead reorders
the positive system there, (K49), (K51) and
(K53) compute that change with its labels.
The two interpretations are not tacitly
identified.

The system $-R_0$ restricts to the two negative
factor systems by (6.20). Thus (K55) for this
system is precisely (6.26) by the first
equality of (K62), with no orbit-dependent
scalar. W6 proves injectivity and equivariance
for $W_b\times W_g$. The second equality of
(K62), U6 and W6 give
$$
       \varphi(\Psi_{\bar b}\otimes\Psi_{\bar g})
                     =\Psi_{\overline{\Phi_1(b,g)}}.              \tag{K63}
$$
This proves C-6.14 on the actual primed pair
spaces. In the two index cases only the first
copy is the image in (6.26). The simultaneous
comparison on both copies was used in U1–U6.
All identities include the rank-zero membership
and covering conventions of C1, and an empty
set of basis vectors gives the zero injection.

## Z9. Specialization at every weight

Let $\nu=(\nu_b,\nu_g)$ be any point of $\Lambda$.
Put $H_0=W(\Lambda)$, so (6.22) gives
$H_0=W_b\times W'_g$ including the even-sign
restriction on the good metaplectic factor.
The point stabilizer is the product
$D_b\times D_g$ of the two integral stabilizers
since each factor acts in its own coordinates.
Equivalently the full Weyl stabilizer is
generated by the reflections of roots vanishing
at $\nu$, all integral. This follows by moving
the real point to the closure of a Weyl chamber
and using the walls through that face, as in
the integral coset calculation. Thus no extra
sign in the full coset normalizer is to be
averaged.

For a finite group $D$ write $e_D$ for its
average. Its kernel is exactly the span of
$dv-v$, since $v-e_Dv$ is an average of such
differences. By C-5.1 applied on each of the
three primed spaces, evaluation factors through
and identifies the image of this projector
with the generalized block. The sector projection
is legitimate since it commutes with the Weyl
action and all finite tensors used in evaluation.
On the source the projector is
$e_{D_b}\otimes e_{D_g}$. Hence its kernel is
exactly that of the tensor of evaluations.
By Z8 the map on its image to the target
average is the restriction of an injection.
This proves the existence and injectivity
of $\varphi_\nu$ with the required square,
and surjectivity of the input evaluations
proves uniqueness.

Move $\nu$ into the dominant chamber of the
integral group by an element of $H_0$.
The two factors then satisfy (3.3) individually
by T2. At that point every simple class is a
surviving evaluation of a basal vector. Indeed
by C-4.7 the evaluations are simples or zero,
and by C-4.1 they span. Distinct simple classes
are a basis, so every one occurs. Apply (K63)
to any two such lifts. Their image evaluates
to a simple or zero by C-4.7. It is nonzero
since the tensor is nonzero over the field
and the specialized map is injective. Finally
evaluation at the original point is evaluation
at its translate after applying the same group
element to a family. This follows from the
inverse in the precomposition convention.
The generalized blocks are the same because
their central characters are identical. The
intertwiner in Z8 therefore transports the
assertion back, proving C-6.16 including all
singular faces.
