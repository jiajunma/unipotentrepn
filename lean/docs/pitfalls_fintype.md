# Why the set of paintings of a fixed shape is finite

[Finiteness.lean](../CombUnipotent/Finiteness.lean) first fixes the type and the left and right shapes, then
restricts each painting to the cells of the left and right diagrams, obtaining a pair of functions taking values in a finite set of symbols.
The cell sets of both diagrams are finite, so the product of these function spaces is also finite.

The restriction map is injective. When two pairs of restrictions are equal, the symbols agree at every cell inside the diagrams. Outside the diagrams, the values are
fixed to be dots by the definition of a painting, so the two pairs of painting functions agree everywhere. The type and shapes are already fixed,
and proof irrelevance handles the remaining proof fields. The key declarations are
`PaintedYoungDiagram.restrict_injective` and `PBPSet.restrict_injective`.

`Finite.of_injective` establishes finiteness, and `Fintype.ofFinite` provides a noncomputable finite type instance.
For the enumeration algorithm and its proof, see [combinatorial algorithm](../blueprint/src/chapters/algorithm.tex).
