# Projected traces for the finite test in Counting

[Issue #781](https://github.com/jiajunma/unipotentrepn/issues/781)
tracks the test used by I1 in the [written induction argument](../../src/chapters/written_induction.tex).
The verified statements are in the [Langlands square chapter](../../src/chapters/langlands_square.tex),
under the Lean namespace `BMSZ.Theory.LeviExtension.CompactBase`.

## Finite separation

Let $A$ be a complex algebra, and $V_i$ a finite family of pairwise
nonisomorphic simple left $A$-modules. For each $i$ fix a nonzero
finite dimensional complex space $E_i$ and linear maps
$b_i:E_i\to V_i$ and $p_i:V_i\to E_i$ with $p_i b_i=1$.
For $a\in A$ and multiplicities $c_i\in\mathbf N$ write

$$F_c(a)=\sum_i c_i\operatorname{tr}_{E_i}(p_i a b_i).$$

[Finite interpolation](../../../CombUnipotent/LeviExtension/WindowDensityIsolate.lean)
gives a single element of $A$ that acts as the identity on a prescribed
finite list of vectors in $V_j$ and kills prescribed finite lists in
all the other modules. Indeed all endomorphisms of the finite product
commute with the coordinate projections, since a nonzero map between
two different simple summands would be an isomorphism. Apply density
to the $j$-th projection and the finite collection of vectors embedded
in their respective coordinates. This uses no scalar endomorphism
hypothesis.

Choose the lists to be images of bases of $E_i$. The interpolating
element then gives $F_c(a)=c_j\dim E_j$. Equality on a spanning set
extends by linearity. Evaluating successively at these elements and
cancelling each positive dimension proves
[uniqueness of the full multiplicity function](../../../CombUnipotent/LeviExtension/WindowTraceMultiplicity.lean).
The proof also covers the empty family by extensionality.

## Exact sequences and ordered products

ACPI307317 proves that [compatible split projections preserve exactness](../../../CombUnipotent/LeviExtension/WindowExactExact.lean).
The ambient operators may carry a projected vector outside the projected space.
Their compressions still intertwine the two induced maps. Consequently
[the final trace along a filtration](../../../CombUnipotent/LeviExtension/WindowFamilyTrace.lean)
is the sum of the compressed traces on all successive quotients when
the initial projected space is zero.

Suppose $U$ is a unital complex subalgebra and $r$ represents $K$
in the units of $A$. If $r(k)$ normalizes $U$, then
$(u r(k))(v r(l))=u(r(k)v r(k)^{-1})r(kl)$. Thus the products $u r(k)$
span $A$ when the two sets of operators generate $A$ as an algebra.
The [test on ordered products](../../../CombUnipotent/LeviExtension/WindowWordMultiplicity.lean)
therefore suffices in the separation argument above.

## Filtering the tests by compact coefficients

[ACPI318319](../../../CombUnipotent/LeviExtension/WindowFamilyMultiplicity.lean)
combines the trace formula and separation. Use the same finite list of
pairwise inequivalent simples for both series. Apply the projected trace
formula to each ordered product $u r(k)$ on both series. Grouping equal
terms by their simple labels gives the sum of the simple traces weighted
by the respective occurrence counts. Equality for all products implies
equality of every count by the preceding test. The two lengths can differ
in the input. The argument uses a nonzero test on every listed simple.

ACPI320331 constructs the compact test itself. Choose a compact-finite
vector in each of finitely many modules, with continuous coefficients.
All coefficients of one such vector factor through the dual of its finite
orbit span. Left translation replaces the testing functional by its
composition with a group action. Thus the [sum of the coefficient spaces](../../../CombUnipotent/LeviExtension/WindowProfileFamily.lean)
is finite dimensional, consists of continuous functions and is stable
under left translation.

For this sum $W$, choose a basis of the span of evaluations from the
evaluations at points $a_i$. Extend the coordinates of that basis to
$W^*$ and use finite dimensional reflexivity to get $b_i\in W$.
Then $f(g)=\sum_i f(a_i)b_i(g)$ on $W$. Write $M_t$ for the normalized
left invariant mean on continuous functions, extended linearly to all
functions. Put
$$
 R(f)=M_t\left(\sum_i f(ta_i)b_i(t^{-1})\right).
$$
If $f\in W$, the integrand is the reconstruction of its left translate
at $t^{-1}$, hence is constant $f(1)$. For continuous $f$,
$g\mapsto R(t\mapsto f(gt))$ equals the mean of
$g\mapsto \sum_i f(ta_i)b_i(t^{-1}g)$ by left invariance.
Each of these functions of $g$ belongs to $W$. Apply the finite
dimensional mean to their coordinates to see that the resulting
function lies in $W$. This gives [one functional](../../../CombUnipotent/LeviExtension/WindowCompactKernel.lean)
for the whole family.

On any locally finite compact action with continuous coefficients,
read the finite dimensional orbit span of $x$ by this functional.
The resulting vector $Px$ satisfies
$\ell(Px)=R(k\mapsto\ell(r(k)x))$ for every linear functional $\ell$.
Separation by linear forms gives linearity and
[naturality for intertwiners](../../../CombUnipotent/LeviExtension/WindowNaturalIntertwine.lean).
Every coefficient of $Px$ is in $W$ by the translated reading above.
Conversely, if all coefficients of $x$ are in $W$, evaluation at the
identity gives $Px=x$. This proves [idempotence](../../../CombUnipotent/LeviExtension/WindowNaturalIdentity.lean)
and identifies the image. A nonzero selected vector gives a nonzero
image. An admissibility bound on the image gives finite dimension.

## Scope

These results require the corresponding compact actions and their
coefficient properties on the actual pairs, generation by the
specified operators and the comparison with traces on the induced
modules. The comparison must use the entire compact group, including
components and the prescribed cover. This batch leaves C-9.4 open.
