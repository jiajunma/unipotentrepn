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

## Scope

ACPI301306 proves this algebraic test. The application still needs
compatible projections along actual composition series, generation
by the test operators and the comparison with traces on the induced
modules. The comparison must use the entire compact group, including
components and the prescribed cover. This batch leaves C-9.4 open.
