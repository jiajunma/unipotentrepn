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

## Scope

ACPI301306 and ACPI307317 give these algebraic steps. The application
still needs the actual compatible projections, generation by the
specified operators and the comparison with traces on the induced
modules. The comparison must use the entire compact group, including
components and the prescribed cover. This batch leaves C-9.4 open.
