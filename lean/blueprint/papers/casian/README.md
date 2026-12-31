# The Casian map on all pair classes

[Counting v4, Lemma 4.11 and (4.15), pp. 33–34](../../../../papers/BMSZ_counting_reduction_v4.pdf#page=33) · [#740](https://github.com/jiajunma/unipotentrepn/issues/740) · [C03](../README.md#correction-index) · [Paper index](../written.md)

## C1. The assertion and the map

Let $G$ be any real group in Harish-Chandra's class in Counting §4,
with the specified $K,\iota,Q=Q_\iota$. Use admissible finitely
generated $(\mathfrak g,K)$-modules, with the whole compact action,
and complexified Grothendieck groups. Choose representatives
$H_i$ of the real Cartans and arbitrary Borels $\mathfrak b_i$
above them. In the target use finitely generated
$(\mathfrak g,H_i)$-modules that are unions of finite Borel modules.
For $I$ any two-sided ideal of $U(\mathfrak g)$ use the image of
the Grothendieck group of objects killed by $I$ on either side.

There is an injective $R(\mathfrak g,Q)$-linear map
$$
 \gamma_G: K(G)\longrightarrow\bigoplus_i K(\mathfrak g,H_i,\mathfrak b_i),
 \quad [X]\longmapsto
           \left(\sum_q(-1)^q[D_i^q X]\right)_i ,
 \qquad
 \gamma_G K_I(G)\subseteq\bigoplus_i K_I(\mathfrak g,H_i,\mathfrak b_i).
$$
Here $D_i^q$ denotes the right derived functor of
$\mathfrak n_i$-power torsion on all Lie modules, where
$\mathfrak n_i$ is the nilradical of the derived Borel.
This is the Euler map in the proof of 4.11.

Use [F1–F4](flags.md) to move each real Cartan to one stable under
the given Cartan involution, carrying its Borel too. The real Cartan
list is finite. Indeed there are finitely many complex compact
orbits on the flag variety by F3. Two stable Cartans in the same
Borel are conjugate by a unique unipotent element in its radical,
fixed by $\theta$ when both Cartans are $\theta$-stable. In fact the element
also lies in the transformed radical by the common-Cartan computation
of F2, applied to the Borel and its transform. This element lifts to
$J$ by F4. If an element of $J$ carries two real stable Cartans to
one another, its adjoint block and the adjoint of that block carry
them in opposite directions, using $\tau$-stability. Its positive
polar part therefore fixes the first pointwise by the finite
normalizer quotient. The compact part carries one to the other.
This proves finiteness and allows a finite direct sum.

Use the polynomial model [T1–T4](torsion.md) on each of these
Cartans. Its terms have zero cohomology outside the finite range,
and the cohomologies lie in the specified target category by T3.
The cochain functors are exact and the long sequence is equivariant
for the displayed actions, so the alternating sum is additive.
By T4 it commutes with every allowed tensor, hence is linear over
the representation ring. By T2 every single term on a module killed
by $I$ is killed by $I$, proving (4.15). This also preserves the
generalized infinitesimal-character subspaces by taking central
powers for $I$.

## C2. Joint injectivity

Suppose the Euler sum vanishes for a finite complex linear combination
of input classes. Take the formal Cartan character in each component.
It is additive on the target because a finite generating Borel span and PBW
bound its weights above and give finite generalized weight spaces,
and exactness on each space follows by finite-dimensional lifting.
By (T4), multiplying by the root denominator gives zero ordinary
cohomology Euler class. By (T3) undo the invertible determinant twist
and the common sign to get zero nilradical homology Euler class.
[B1–B3](borels.md) propagate this vanishing from the single chosen
Borel to every Borel over that Cartan.

Use the homology sheaves of (P2) with alternating signs. By (P3) of
[P1–P5](points.md) their virtual class has zero derived point tests
at every orbit representative. [D1–D3](detection.md) remove these
orbits in succession, proving the class zero. [D4–D5](detection.md)
take its global Euler class and give $|W|$ times the starting virtual
pair. This proves joint injectivity. In particular no independence
of real distribution characters or character formula on a regular
chamber is needed.

## C3. The Borel convention and the application

Apply the map pointwise to a coherent family. Central powers ensure
the required block at each point, T4 preserves the translation
equations, precomposition by $W(\Lambda)$ commutes with the map,
and C2 gives injectivity. If the input at a regular dominant point
is simple with annihilator $I$, each target composition factor
there has annihilator containing $I$. Indeed apply C1 to that simple
before taking alternating sums. This is the ideal implication used
in Proposition 4.10, even when different terms cancel.

For the passage through 4.9 let $\sigma$ be an irreducible Cartan
type with highest differential $\xi_{\mathfrak b'}(w\nu-\rho)$.
At $\nu+\beta$ the increment is $\xi_{\mathfrak b'}(w\beta)$.
In particular
$$
      \Gamma_{\nu+\beta}=\Gamma_\nu\otimes\xi_{\mathfrak b'}(w\beta)
$$
uses the actual $H$-character pulled back via $\iota$. It is defined
because $Q$ is Weyl stable. The root spaces and all allowed finite
tensor weights shift by characters of this same lattice, so every
lattice orbit of types is preserved as a summand. Inside one such
orbit there is at most one type at each fixed differential, since
the increment has differential the indicated lattice element and
$\xi_{\mathfrak b'}$ is injective on it. Only finitely many orbits
meet the possible highest differentials in a fixed block. For each
differential there are at most finitely many irreducible types.
On $T^0$ the action is fixed by the differential, and induction of
this type to $T$ is finite dimensional by finite index and contains
all such types by the evaluation adjunction. The split action on
a simple type is scalar.

On the Verma module induced from $\sigma$ the underlying Lie action
is a direct sum of $\dim\sigma$ copies of the ordinary Verma action.
The simple head is the corresponding sum of ordinary heads with
$H$ acting by the adjoint action on lowering words and by $\sigma$
at the top. To see simplicity, any nonzero Lie submodule of a
finite direct sum of this single simple is a sum of copies,
determined by its highest vectors. An $H$-stable highest subspace
is zero or the full $\sigma$. Conversely a simple Borel-finite
object has a highest vector by the same bound on weights and gives
such a quotient by taking a simple $H$-subspace of its highest
eigenspace. Thus forgetting $H$ inside one lattice orbit sends
distinct simple classes to nonzero multiples of distinct ordinary
classes, and preserves the exact annihilator. The ordinary highest
weight argument uses [the central-character and length calculations](../../../../papers/BMSZ_annihilator_varieties.tex#L187).

Consequently in the application one can pass to separate copies of
the ordinary module, one for each occurring lattice orbit. At a
regular dominant point containment of annihilators gives inclusion
in the left span by C-3.19. A change to the fixed Borel is by an
inner automorphism and preserves these ideals. With the basal
evaluation and matching of C-3.15 and C-4.6 this proves the required
restriction to the two-sided bound of C-4.10. Those highest weight
and matching results occur **after** the proof of C-4.11. The proof
of C-4.11 itself ends at C2 and applies to all classes, including
singular blocks.
