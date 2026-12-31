import CombUnipotent.Theory.PaperRow

/-! # Obtain a row on (2.2) using the registered ordinary type A inputs -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket GoodUnitary.Fair
open UnitaryLift TypeA

namespace Paper
variable {D : LocalData} [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hWeaklyFair : Fact (LocalData.WeaklyFairOn D)]

omit hWeaklyFair in
theorem linear {L : A.Linear} {F : Linear.Family L} (B : Linear.Segments F)
    (c : A.Problem.linear L ∈ D.typeA) :
    Row D (F.frame.Special (plain _) L.rows) (Nat.card (Linear.Paint L)) :=
  .linear B (hAFiltration.out _ c) (hAFamilies.out _ c)
    (hACartans.out _ c)

/-- Only the ordinary weakly fair theorem is needed from the unitary
register. In particular the register used for the recursion in §12.2
may be empty here. -/
theorem unitary {C : UnitaryFamily} {cv : Bool} {pq : Signs}
    {xs : DualPart} {hs : xs.SortedGE} {P : A.Unitary hs cv pq}
    {E : C.Place P} {F : GoodUnitary.Fair.Derived}
    (k : UnitaryFamily.AtSignature E F) (f : F ∈ D.weaklyFairModules)
    (c : A.Problem.unitary P ∈ D.typeA)
    (a : (C.frame (cv,pq)).Atlas (C.M.rep (cv,pq)))
    (d : (C.frame (cv,pq)).Differentiated) :
    Row D ((C.frame (cv,pq)).Special (C.deck (cv,pq)) xs) (unitaryCount cv xs pq) :=
  .unitary k (hWeaklyFair.out _ f) (E.counting c) a d

end Paper

end BMSZ.Theory
