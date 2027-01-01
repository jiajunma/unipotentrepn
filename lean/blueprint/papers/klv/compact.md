# The compact Cartan standard in the pair category

[Counting v4, (4.2)–(4.4)](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=29) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Direct images](image.md) · [Continuation](families.md)

We use the algebraic submodule convention for the standard.
For comparison of conventions see [Adams–van Leeuwen–Trapa–Vogan,
(6.4) and §9](https://math.mit.edu/~dav/hermitianFormsSMF.pdf#page=51)
and [Renard–Trapa, §1.2](https://www.math.utah.edu/~ptrapa/ertRT1.pdf#page=6).
The latter uses dominance of the real part. The convention
of (3.3) only tests negative **integers**. We compare
at a strictly dominant real marking and spell out the
fixed-chamber construction for (3.3) as well.

## Z1. Which character enters the complex

Take a Levi $L$ centralizing the split part of a stable
Cartan $H=T A_s$ in one of the groups in §6, with its
full compact subgroup $K_L$ and algebraic compact
group $J_L$. Here $A_s$ is the positive split subgroup.
All roots of $\mathfrak l$ are imaginary, and
$\mathfrak a_s$ is central in it. Write $\lambda=\xi q$
and let $+$ be the imaginary system specified by
$\xi R_0$ in (4.2). Use half sums $\rho_c,\rho_n$
of its compact and noncompact roots, respectively,
and put $\rho_I=\rho_c+\rho_n$ and
$s=\#\Delta_c^+$. Assume regularity and that the
pairings of $\lambda$ on the positive imaginary
coroots are not negative integers. Set $\Gamma=\Gamma_q$.
Then
$$
       d\Gamma=\lambda+\rho_n-\rho_c,\qquad
       F=\Gamma|_T+2\rho_c,\qquad dF=(\lambda+\rho_I)|_{\mathfrak t}.
                                                                    \tag{K56}
$$
Additions to a character use actual root characters,
including on components. Extend the differential on
the split center by $\lambda$.

Here is the right derived compact induction convention
for this inducing pair, often called the Zuckerman
construction. Put $\mathfrak b^\pm=\mathfrak h+
\mathfrak n^\pm$ for the two opposite Borels in
$\mathfrak l$. In the coinduced module
$$
        M=\operatorname{Hom}_{U(\mathfrak b^+)}
                 (U(\mathfrak l),F)_{T\text{-finite}},             \tag{K57}
$$
the positive radical acts trivially on $F$. Lie
letters act by right multiplication on the argument
and $T$ acts by conjugation on that argument and
its action on $F$. Use degree $s$ of the derived
compact functor in Z2 below. In the convention with
the imaginary rho cover, the genuine Cartan
character of differential $\lambda$ is obtained by
tensoring $\Gamma$ by $2\rho_c$ and dividing by
the tautological $\rho_I$. Removing this rho
once more gives the actual inducing character
$\Gamma-2\rho_n$ on the Cartan. The top exterior
factor of the positive radical adds $2\rho_I$,
giving exactly $F$. This calculation specifies
the input also without any rho cover. The split
character is left in the pair throughout.

At the flag $y$ of $\mathfrak b^-$ use the scalar
$\lambda-\rho_I$ in physical coordinates. The
flat fibre (K12) is $\Gamma|_T-2\rho_n$ because
$p_y=-2\rho_c$. The kernel of the flag equations
for the module supported at the **point** has
character $F$, since the full tangent determinant
adds $2\rho_I$. For the closed $J_L$-orbit of the
same flag the normal determinant adds $2\rho_n$
instead, so the kernel on the orbit has character
$\Gamma|_T$. The orbit is closed by the fixed
locus argument of U1, since $\theta$ fixes this
Borel. Its stabilizer is $T_{\mathbf C}N_c^-$
by F4 of the Cartan calculation, where $N_c^-$
uses the negative compact letters. The notation
$T_{\mathbf C}$ includes the component group.

The point module has sections
$$
           M^-=U(\mathfrak l)\otimes_{U(\mathfrak b^-)}F
                                                                    \tag{K58}
$$
by the point calculation of L2 and PBW. This
Verma module is simple. The point module is
simple even without equivariance by normal
derivatives. L2–L4, in their nonequivariant
form, give exactness and detection at this
antidominant parameter for the negative Borel,
and the inverse by tensoring over the global
ring. This applies to the Levi by the same
flag argument, including its center. There
is a map to (K57) sending the generator to
the functional on $U(\mathfrak b^+)U(\mathfrak n^-)$
given by the character on the first factor
and augmentation on the second. It is killed
by the negative letters, has character $F$
and is nonzero. The two modules have the same
finite weight dimensions by PBW. For (K57)
the $T$-finite part of the product of dual
weight spaces is their direct sum, since all
roots are imaginary and the split part acts
centrally. Simplicity therefore proves that
the map is an isomorphism of pairs with $T$,
including on the disconnected part.

## Z2. An explicit derived compact functor

For a locally $T$-finite $(\mathfrak l,T)$-module
$M$ the relevant complex is
$$
 C^i=\left(\mathbf C[J_L]\otimes M\otimes
                  \bigwedge^i(\mathfrak k_L/\mathfrak t)^*
                                                  \right)^T .    \tag{K59}
$$
Use the relative Lie cochain differential, with
the diagonal action on functions by differentiation
of $j\mapsto j\exp(uX)$ and on $M$ by $X$.
Equivalently cochains are horizontal equivariant
forms on the group with coefficient differential
given by the action on $M$. The invariance imposes
$f(jt)=t^{-1}f(j)$ with the action on the form
indices included. The left compact action translates
$j$, and $Z\in\mathfrak l$ acts by
$\operatorname{Ad}(j^{-1})Z$ on $M$. This action
commutes with the differential since differentiating
that coefficient in the $X$ direction subtracts
its bracket with $X$. Its compact derivative
agrees on cohomology with the left compact action.
Indeed the difference is the Lie derivative with
connection in the left motion on the group, which
is the differential anticommutator of contraction
by that motion. The field is invariant under the
right $T$-action, so contraction descends. This
constructs the full pair on cohomology.

For precision, (K59) computes the right derived
functors of the degree-zero compact functor. In
degree zero the equation is parallel translation
in every compact direction, with the prescribed
$T$ action. Equivalently it gives the right adjoint
to forgetting $K_L$ down to $T$. Given a map from
a full pair after forgetting, send a vector $v$
to the function obtained by applying the map
to $j^{-1}v$. In the reverse direction evaluate
at the identity. Equivariance and the equation
give the two inverses. This also distinguishes
component choices when the compact group is
disconnected.

Here is a resolution check. For a finite irreducible
compact test $D$ the multiplicity complex is the
relative complex with coefficient $D^\vee\otimes M$.
Indeed evaluation at the identity identifies
$\operatorname{Hom}_{K_L}(D,\mathbf C[J_L])$
with $D^\vee$ under right translation by matrix
coefficients, using F1 of the compact comparison.
This relative complex computes
$\operatorname{Ext}^i_{(\mathfrak k_L,T)}(D,M)$.
Resolve $D$ by
$$
 U(\mathfrak k_L)\otimes_{U(\mathfrak t)}
             (\bigwedge^i(\mathfrak k_L/\mathfrak t)\otimes D)
$$
with the two actions and the projected bracket
in the homology differential. It is the quotient
of the ordinary free Lie resolution by the
$\mathfrak t$ balancing and wedges containing
$\mathfrak t$. The balancing cancels the boundary
of a wedge with one such entry by the infinitesimal
diagonal action, including on the other wedge
factors. The square is therefore zero. Its leading
complex for PBW order plus wedge degree is the
polynomial Koszul complex on the quotient vector
space, proving exactness by descending order.
The terms are projective by adjunction to $T$
and compact averaging. The category of locally
$T$-finite pairs has enough injectives. Coinduce
a $T$-module with its differential from
$U(\mathfrak t)$, taking the $T$-finite part, and
use $m\mapsto (u\mapsto um)$ for the embedding
into the coinduction of the underlying module.
The evaluation adjunction and exactness over $T$
give injectivity. Restriction from $\mathfrak l$
to $\mathfrak k_L$ preserves injectives since its
left adjoint is free induction by PBW and hence
exact. Thus every multiplicity complex in (K59)
has zero higher cohomology on injectives. The
compact tests are exact and detect zero on the
entire locally finite category. The usual
successive short exact sequences against an
injective resolution now prove the asserted
derived-functor identification, with the full
pair action because the maps of (K59) are natural.

## Z3. Moving the point

We identify (K59) with the closed orbit calculation.
Use the frame construction R2 for the Levi. Its
matrix group can be taken to be the complex Levi
in (6.1), using its weight torus and the inverse
image of the compact group. Only (K11), O5 and
the volume rule are needed here, so primitivity
of a rank-one coroot is unnecessary. The weights
are rational in this torus and $d$ can again be
chosen sufficiently divisible. Write $X_L$ for
the frames, $C_y$ for the frame torus over $y$,
and $O_X$ for the inverse image of $J_L y$.
Use hats on the acting groups in case of a
central frame cover, taking the full preimage
also on the compact Cartan. Then
$$
    D_0=\widehat J_L/\widehat T_{\mathbf C}
                       =J_L/T_{\mathbf C}
$$
is affine of dimension $2s$. Indeed it is the
orbit of a regular Cartan tuple. Its stabilizer
is the indicated full centralizer and F3 of the
Cartan calculation gives ordinary closedness
of each of the finitely many components. Thus
it is closed algebraically by the density
argument in U1. The homogeneous identification
is regular with regular inverse using the
local étale sections as in M4.

Let $D_y$ be the operator module on $X_L$ supported
on $C_y$ for the label of Z1. It is the normal
extension of the system on $C_y$ from (K11)
with the specified flat character $\sigma$.
It is strongly equivariant under the lifted
compact Cartan and the powered frame torus.
In left notation its global sections at the
chosen power weight are (K58) by O5, and there
is no higher cohomology. The latter follows
by filtering by normal order over the affine
$C_y$ as in E2. The same construction applies
to the closed orbit module $\mathcal H$ on
$X_L$, supported on $O_X$ and restricting to
the given flat system there in the normal
extension sense of F2.

On $D_0\times X_L$ take the translates of
$D_y$ in the following precise way. Over
$\widehat J_L\times X_L$ use the coordinates
$(j,x')$ with $x=jx'$ in the target copy
of $X_L$. Take the constant connection in $j$
times $D_y$ in $x'$, descending under
$(j,x')\mapsto(jt,t^{-1}x')$ to the product
in the coordinates $(j\widehat T_{\mathbf C},x)$.
Call the resulting module $\mathcal N$.
The descent can be checked on local étale sections.
Over the group the pullback identifications
for two local sections agree along variable $t$
because the $\widehat T_{\mathbf C}$ action is
strong, exactly as for the action pullback in E3.
Thus they are operator identifications satisfying
the cocycle condition. Modules over functions
descend by the equalizer in M4 and the differential
operators descend by their compatibility in étale
coordinates. Equivalently $\mathcal N$ is the
normal extension from the smooth closed subspace
$$
            Z=D_0\times_{J_L y} O_X
                      \ \subset\ D_0\times X_L
$$
of the pullback of the flat system of $\mathcal H$.
Indeed on the group cover this is the same
support and the same flat system by its action
linearization, and normal extension commutes with
this smooth pullback by the local basis in F2.

Project to $X_L$ by $p$. On $Z$ the map to $O_X$
is an affine-space fibration with fibre
$T_{\mathbf C}N_c^-/T_{\mathbf C}\simeq N_c^-$.
The quotient notation here means cosets of the
right $T_{\mathbf C}$. Exponential root coordinates
identify the fibre with $\mathbf A^s$. Pulling to
local étale sections of $J_L\to J_L y$ gives
products. On a product the relative polynomial
de Rham complex of this pullback has just
the constants of the fibre. The homotopy on
positive total degree is contraction with the
Euler field divided by polynomial degree plus
form degree. The inclusion of constants is
independent of the chart. Flat base change
for this calculation follows by tensoring
the chart complex in (K50), so local exactness
descends. By F1–F2 and W2 this proves
$$
                            p_+\mathcal N=\mathcal H[s].          \tag{K60}
$$

Compute global cohomology of the other description
of $p_+\mathcal N$ by (K50) and take the frame
weight $-dt$. Before the shift $[2s]$ this gives
precisely (K59) for $M^-$. To verify the assertion
on terms, first push the individual relative
form terms to $D_0$. After the group base
change their sections in the $X_L$ variable
are those of $D_y$ with form indices in
$\bigwedge^i(\mathfrak k_L/\mathfrak t)^*$,
in the moving coordinates. There are no higher
terms by the preceding normal filtration, flat
base change and affineness of $D_0$. The
sections over $D_0$ are exactly the equivariant
functions in (K59). The finite frame kernel
on the chosen weight disappears by O5. For
the differential hold $x$ fixed and change
$j$ to $j\exp(uX)$. Then $x'$ changes to
$\exp(-uX)x'$. The extra derivative is the
operator action of $X$ with the sign of P1.
The differential on left invariant frames adds
the projected bracket, giving the relative
cochain formula. Left translation acts on $j$
and a Lie letter on the target acts on the
moving point by $\operatorname{Ad}(j^{-1})Z$.
This verifies the equality as complexes with
both actions.

On the right of (K60), taking this weight gives
the closed orbit module on the flag with no
higher cohomology by L3. Hence (K59) has only
degree $2s-s=s$, where it is **the sections
of that closed orbit module**. This module of
sections is nonzero and simple by L4 and
simplicity of the rank-one homogeneous system
with all components retained. The result
includes $s=0$, including the case of a torus
Levi, and gives the specified split character.
It identifies the inducing pair without using
an equivalence with a category of globalizations.

## Z4. The lowest compact type at a strict marking

As a normalization check, assume $\lambda$ is
strictly positive on the chosen positive
imaginary coroots. At the closed orbit the
level-zero part of the normal derivative
filtration is the homogeneous line of character
$\Gamma|_T$ by Z1. Its weight is dominant for
the compact positives. Indeed the pairing of
$\lambda$ with a compact simple coroot is a
positive integer by the compact circle and
(K56), and $\rho_I$ pairs by at least one,
while $2\rho_c$ pairs by two. The higher
quotients have fibres that line times the
symmetric powers of the normal space. Its
weights are the positive noncompact roots.
This description follows by changing the
normal derivative basis and retaining the
top order, in which no derivatives of
transition coefficients enter.

For the connected compact group, by evaluation
on the homogeneous orbit, a finite irreducible
can occur in such a section space only if
its highest weight is one of the fibre weights.
In fact an equivariant map into the section
space is a map of the representation into
the fibre for the negative compact Borel.
The map is determined by a highest vector
since the negative letters generate from it.
At level zero the dominant weight gives
exactly one copy by taking the highest
quotient modulo the negative letters. The
finite representation with this weight exists
on the given group. To see the group condition,
integrate the compact root strings on the
simply connected derived cover and the torus
differential on the covering central space.
The kernel acts by the character of the
highest weight since it is central, and
that character is trivial there because
$\Gamma$ is on the given torus. More explicitly, to
obtain the finite Lie module take the simple
Verma head. For each simple root of the
compact algebra the lowering power one beyond
the prescribed nonnegative integer gives a
singular vector, hence vanishes on the head.
Both simple letters therefore act locally
nilpotently by commuting past PBW words.
Their exponentials preserve the weight list
by the rank-one reflection calculation. Every
weight lies below the highest one, so by
applying the longest element it also lies
above the opposite extremal weight. This
leaves only finitely many weights, each of
finite multiplicity. Integration of the Lie
matrices on the simply connected cover is by
solving the left invariant differential system
along paths. Differentiating a homotopy gives
path independence by the bracket identity
and uniqueness of the linear equation.
A central kernel element lies over the
compact torus, and in the connected derived
cover belongs to its lifted maximal torus by
compact conjugacy. This proves the kernel
test just used. For every positive
normal degree the norm of the highest weight
plus $2\rho_c$ is strictly larger than
$\|\lambda|_{\mathfrak t}+\rho_I\|$. Indeed the
difference of the two vectors is a nonempty
sum of positive imaginary roots, each pairing
strictly positively with $\lambda+\rho_I$.
Use an invariant positive metric on the real
weight space. Compact exactness and the
inclusion of the level-zero part give the
assertion for all sections. Every section lies
in some level by a finite chart cover.

For components, translate the compact highest
weight system to the same chamber in each
component. The stabilizer of this connected
compact type in $K_L$ is $K_L^0 T$.
Indeed an element stabilizing it can first
be adjusted by the connected group to normalize
the compact Cartan and preserve the compact
positive system. It then preserves $\Gamma$
on the connected torus and fixes the regular
$\lambda+\rho_I$ on the full Cartan, since
the split directions are central. Its Weyl
element is trivial by regularity, so it is in
$T$. Conversely $T$ acts on the connected
type, compatibly with the prescribed highest
line. More explicitly the negative Borel
evaluation at level zero carries the full
$T$ action on that line by $\Gamma$. The
space of sections on a connected orbit
component restricts to the one connected
type just computed and carries its extension
to $K_L^0 T$ by this action. The other
components give distinct conjugate types,
each once, by the stabilizer calculation.
Their sum is irreducible for $K_L$ since
any invariant subspace is a sum of the
distinct connected types and the permutations
are transitive. Thus the lowest full compact
type has precisely the convention of (4.2),
including the genuine value in either cover.
