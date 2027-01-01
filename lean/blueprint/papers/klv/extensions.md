# The two bases on actual pairs at a regular point

[Counting v4, C-6.14](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=48) · [#758](https://github.com/jiajunma/unipotentrepn/issues/758) · [Operators](operators.md) · [Direct images](image.md) · [Bar comparison](uniqueness.md)

Write $H=\widehat J\times A$ for the group acting on $X$
in R2. We compare the M5 test at $v=1$ with modules on
the primed part of the flag. The point of using $X$ first
is that the homogeneous systems on its orbits come from
finite covers even when the scalar twist downstairs is
not integral.

## E1. Affine inclusions

Each orbit inclusion $j:O\to X$ is an affine morphism.
First work on $Y$. Send $y$ to $(y,\theta y)$ in the
product of flags and use the diagonal complex group
orbits there. Such an orbit is affine **over the first
flag**, by the translated opposite charts of F2 in
[the flag calculation](../casian/flags.md). Over each
chart it is a product with a Borel orbit, an affine
space. Indeed at a Weyl representative the common
positive letters give the unipotent stabilizer. Multiply
the other positive root groups in a fixed order then
the common groups. Solving in increasing height gives
unique regular coordinates on the unipotent radical,
and the first factors give the quotient. The quotient
description is algebraic, for instance using the local
étale sections of the orbit map as in M4 and descending
these coordinates. An affine scheme over the first flag
maps affinely to the separated product over that flag
by the closed graph and affine base change. The inclusion
of the product orbit is therefore affine.

A product orbit meeting this graph is preserved by
$(y_1,y_2)\mapsto(\theta y_2,\theta y_1)$. Its fixed
locus is precisely the intersection with the graph.
As in U1 every $J$-orbit there is open and closed.
Indeed the fixed tangent is the image of the fixed
Lie algebra under the simultaneous action by averaging,
and the central kernel has no effect. A union of such
components is closed also algebraically, by density
of an orbit in its algebraic closure in the ordinary
topology. Thus each inclusion into $Y$ is affine by
base change and closed immersion. Pull back by the
torsor, using R2. This proves the assertion.

## E2. Taking a direct summand before passing to sheaves

For a finite homogeneous system $L$ on $O$ let $N_L$
denote its canonical right module, that is, its
algebraic flat bundle tensored with $\omega_O$.
We claim $j_+N_L$ is coherent and concentrated in
degree zero. Write $B=\overline O\setminus O$ and
factor $j$ as the closed inclusion in $X\setminus B$
followed by that open inclusion. F2 gives the
normal derivative module on the open complement.
Its ordinary direct image has no higher terms.
On the preimage of an affine chart of $X$ filter
by normal order, equivalently by the powers of
the ideal killing a section. Successive quotients
are quasi-coherent on the part of $O$ in this
chart, which is affine by E1. Thus they have no
higher cohomology. Filtered unions commute with
this cohomology by the finite affine chart calculation
of D4. This proves the assertion about degrees,
and identifies the result with the ordinary push
of those normal derivatives. It gives the
algebraic group linearization by the product
chart argument of D4. For the closed part the
differential follows from (K30) on the kernel
of the equations and the commutator on normal
derivatives, and for the open part by restriction.
Thus the result is strongly equivariant.

To prove coherence and the boundary calculation,
choose a finite étale cover $V\to O$ from M4 on
which the system is trivial. The finite push of
the canonical right module contains $N_L$ as
summand, using as many copies as necessary.
Indeed over the component cover the regular
finite representation contains all irreducibles
and the projections descend with their flat
connections. Work component by component.
Apply G4 to the closure of the orbit component
with the function field extension from the
chosen cover component. Prescribe the reduced
inverse image of its boundary to be crossing by
the last argument there. This gives a smooth
source $\bar W$ projective over that closure,
and projective over $X$ by composition. With
$f:\bar W\to X$ the resulting map, the preimage
$W$ of $O$ is the complement of the crossing
divisor. Indeed distinct components of the smooth
orbit are closed in it. Over $O$ the map factors
through $V$ by normalization. Equivalently,
elements integral over a chart of $O$ have
regular pullback in the chosen field on its
smooth inverse image, by normality. The map
$W\to V$ is generically finite projective, by
the closed graph over $O$ and base change.
The dimension of $\bar W$ is $e=\dim O$.

By F5 and the finite summand above, $N_L$ is a
retract of the sum of these pushes from $W$ to
$O$. F1 gives, with $u:W\hookrightarrow\bar W$,
$$
       j_+N_L\quad\text{a retract of}\quad
                       \bigoplus f_+ u_+\omega_W .                 \tag{K42}
$$
The isomorphisms for composition here use the actual
maps $W\to X$. Coherence follows from F6 and F1
by taking the induced summand on cohomology. The
retract need only be taken in ordinary operator
complexes. In particular no equivariant resolution
of singularities or equivariant lift of a
topological projection has been used.

## E3. Ordinary and zero extensions

Define $j_\dagger N_L=\mathcal D_X j_+ N_{L^\vee}$
using (K31). By O4 it too is a strongly equivariant
module. On the open complement of $B$ both extensions
give the normal derivative module by F2 and O2.
We have
$$
 \begin{aligned}
     \mathrm{DR}_X(j_+ N_L)&\simeq Rj_* L[e],\\
     \mathrm{DR}_X(j_\dagger N_L)&\simeq j_! L[e].
 \end{aligned}                                                     \tag{K43}
$$
Indeed by (K39) and F6 the ordinary test of every
term on the right in (K42) is a direct image from
$W$ with no support condition, passing through $O$.
Thus its costalk restriction to $B$ is zero by
open adjunction. For the other calculation use
the retract (K42) for $L^\vee$, apply operator
duality and (K38), then (K39) and the second part
of (K41). The result on every term has zero stalks
on $B$ by proper base change. Both vanishings pass
to retracts. On $X\setminus B$ the closed comparison
(K39) and O2 give the required system shifted by $e$.
The two canonical adjunction maps are therefore
isomorphisms by the support triangles of T1.

These last identifications retain the full actions.
For detail, for a strongly equivariant module the
linearization on $H\times X$ intertwines the two
operator pullbacks by action and projection.
It already intertwines the fibre operators by
covariance. Differentiating in the group coordinate
adds a fundamental field on the action side and
the derivative of the linearization on the other.
These are equal by strong equivariance. This
verifies the remaining operator generators.
In left notation projection is exterior product
with ordinary functions. Its analytic test is the
smooth pullback shifted by $\dim H$. To check it,
resolve in the second coordinate by O1 and in
the first by O2. After tensoring with analytic
functions contract the first-coordinate forms in
small balls, by radial integration with holomorphic
parameters. The natural pullback comparison uses
the constant functions in this factor. It is an
isomorphism on those induced terms and hence
on the complex. Action is the same calculation
after the product automorphism. This gives the
linearizations of the tests with the composition
law by pullback. The closed normal test uses the
natural map (K39), compatible with these product
charts by its construction. Equivalently the
Koszul complex for the normal equations leaves
their quotient on the test of the right transfer,
with derivative strings eliminated. Thus the
leading local system carries exactly its prescribed
linearization. The two adjunction maps proving
(K43) are canonical from this restriction, so
they intertwine all components. No summand choice
in (K42) enters these maps.

## E4. The simple object

For $L$ an irreducible equivariant system, consider
the map
$$
                    j_\dagger N_L\longrightarrow j_+N_L          \tag{K44}
$$
extending the identity off $B$. This map exists
uniquely by ordinary restriction adjunction for
the open complement since E2 identified the
target as the direct extension. In particular
it is equivariant. That adjunction shows the
target has no submodule supported on $B$, and
O4 gives the dual assertion for quotients of
the source. The image $M_L$ is therefore simple
in the equivariant category. Any nonzero submodule
meets the open and restricts there to the whole
simple homogeneous module by O3 and F2. Its
quotient is then zero by the second assertion.
The same reasoning shows it is the unique simple
submodule of $j_+N_L$.

Every simple is obtained in this way. Take a
maximal orbit in its support, remove the rest
of the support, and project its nonzero leading
system to an irreducible equivariant quotient
by O3. Open adjunction gives a nonzero map from
the simple module to the corresponding ordinary
extension. For this assertion one may remove
also the other maximal components. The ordinary
extension is unchanged, since away from the
boundary of the chosen orbit its support on
the complement of the orbit is empty. The
simple injects and must be $M_L$. Different
orbits or different irreducible systems give
different modules by support and restriction.
This reasoning keeps any central character of
the action on the homogeneous system, with the
dual character used inside $j_\dagger$.

We claim that the test of $M_L$ is precisely
$\operatorname{IC}(L)$ and the test is exact
into the perverse heart on the entire equivariant
category. Induct on the dimension of the support.
The kernel $K$ and cokernel $Q$ of (K44) are
supported on $B$. By the induction hypothesis
and O3 their tests are perverse supported there.
This includes the initial case of an empty
boundary. On $X\setminus B$ the image test is
the given shifted system on its closed orbit.
On $B$, with inclusion $i$, the two short exact
sequences of (K44) give
$$
 \begin{aligned}
     i^*\mathrm{DR}(M_L)&\simeq i^*\mathrm{DR}(K)[1],\\
     i^!\mathrm{DR}(M_L)&\simeq i^!\mathrm{DR}(Q)[-1]
 \end{aligned}                                                     \tag{K45}
$$
by (K43). The terms before the shifts on the
right are perverse on $B$ by closed support.
Thus both strict tests of T4 hold and they
identify the image test with the middle
extension. In particular it is constructible,
also seen from the two triangles and T2.
The result for modules with this support
dimension follows by a composition series,
since a triangle whose two outer terms are
in the heart gives an extension there. The
long exact sequence of perverse layers now
proves exactness. The proof works for systems
permuted on disconnected components since the
two tests and the uniqueness statement are
equivariant by E3 and T4.

## E5. The regular scalar block

Use the $\mathcal D_t$-module obtained from the
ordinary extension in E2 by (K30) and O5 and
denote it by $\mathcal I_R(\gamma,q)$. The simple
submodule of E4 gives $\mathcal L_R(\gamma,q)$.
Here $\gamma$ is the paper parameter and $L$ is
(K11)–(K12). In particular the ordinary extension
on $Y$ is obtained by the normal derivative
construction in L5 followed by ordinary direct
image across its boundary. Indeed in local
frames that operation tensors the normal strings
by all Laurent powers with the stated Euler
weights. Taking the chosen weight commutes with
the open equalizers by exactness. The affine
inclusion argument E1 applies also downstairs.

At a regular $q$ antidominant for $R$ on the
integral roots, put
$$
 I_R(\gamma,q)=\Gamma(Y,\mathcal I_R(\gamma,q)),\qquad
 L_R(\gamma,q)=\Gamma(Y,\mathcal L_R(\gamma,q)).
$$
These are admissible finitely generated pairs by
L4. The latter are nonzero, are precisely the
simples in the specified sector, without repetitions,
and each is the unique simple submodule of the
respective former one. Indeed O5 and L4 are exact
equivalences for the exact scalar block. A simple
in the generalized block has exact character
by central nilpotence and simplicity, so the
same list exhausts it. All subobjects of these
exact-character modules still have exact
character.

On the Grothendieck group at this point take
the alternating stalk test of the equivariant
de Rham object on $X$, with the shift sign
$(-1)^{\dim O}$ at an orbit $O$, resolving the
actual stabilizer characters. This is well
defined by E4 and the equality of the simple
lists in the two blocks, or by taking simple
factors first. It identifies
$$
             [I_R(\gamma,q)]\longmapsto E_\gamma,\qquad
             [L_R(\gamma,q)]\longmapsto B_\gamma(1).              \tag{K46}
$$
Indeed for the latter this is (K9) at one by
E4. For the former (K43) gives the ordinary
direct extension. It has the same class as
the zero extension. Conjugate topological
duality exchanges them and fixes each simple
perverse equivariant object by T4 and the
finite group metric of M5. Both belong to
the heart by E3–E4. More explicitly, take a
series on the operator side and apply the
exact test. Its factors are the equivariant
middle extensions, so dualization gives the
same sum for the other extension. The zero
extension has just the indicated leading
stalk with that sign. This proves (K46).
The unitriangular matrix of M5 at one shows
the test is an isomorphism and the ordinary
extensions give a second basis.

In particular at corresponding regular points
antidominant for the two restricted systems and
the ambient system, the rule
$$
        [I_{R_b}(b,q_b)]\otimes[I_{R_g}(g,q_g)]
            \longmapsto [I_R(\Phi_z(b,g),q)]                     \tag{K47}
$$
is injective and sends the two simple classes
to the corresponding simple class. Use U6
and (K46), with $(q_b,q_g)=z^{-1}q$. This is
the geometric change of basis on the actual
pairs. The identification of the ordinary
extensions with **the particular standard
parameters of (4.4)** and the action on their
coherent families will use the rank-one and
induction calculations.
