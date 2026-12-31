import CombUnipotent.LocalData

/-! # Counting Theorems 2.12, 2.15, 2.16 and 7.5 on the selected type A problems -/

noncomputable section

namespace BMSZ.Theory.A
open Orbit TypeA Counting Counting.JInduction Counting.Continuation Counting.Symmetric
open scoped Classical

variable {xs g b : DualPart} {p : ℕ} {hs : xs.SortedGE} {cv : Bool} {pq : Signs}

variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hTopCells : Fact (LocalData.TopCellsOn D)]
  [hLands : Fact (LocalData.LandsOn D)] [hBarbasch : Fact (LocalData.BarbaschOn D)]

namespace Linear
variable {L : Linear} (h : Problem.linear L ∈ D.typeA)

omit hACartans hVogan hTopCells hLands hBarbasch in
include h in
theorem witness : Nonempty L.model.Witness :=
  L.model.combine (hATranslation.out _ h) (hAFiltration.out _ h)
    (hAFamilies.out _ h)

omit hVogan hTopCells hLands hBarbasch in
include h in
theorem count_eq :
    Nat.card L.model.U = Nat.card (Paint L.quaternionic (diagram L.rows L.sorted)) :=
  L.count (witness h).some (hACartans.out _ h)

omit hTopCells hLands hBarbasch in
include h in
theorem thm_2_12 : Function.Bijective L.parameter :=
  L.classification (witness h).some (hACartans.out _ h) (hVogan.out _ h)

end Linear

namespace Unitary
variable {P : Unitary hs cv pq} (h : Problem.unitary P ∈ D.typeA)

include h
omit hACartans hVogan hTopCells hLands hBarbasch in
theorem witness : Nonempty P.model.Witness :=
  P.model.combine (hATranslation.out _ h) (hAFiltration.out _ h)
    (hAFamilies.out _ h)

omit hVogan hTopCells hLands hBarbasch in
theorem count_eq : Nat.card P.model.U = unitaryCount cv xs pq :=
  P.count (witness h).some (hACartans.out _ h)

omit hVogan hTopCells hLands hBarbasch in
theorem thm_2_15 (s : Split xs (required cv xs) g b) :
    Nat.card P.model.U = Nat.card (Shifted (diagram g s.sortedG) b.sum pq) :=
  (count_eq h).trans (TypeA.thm_2_15 hs P.positive s pq)

omit hVogan hTopCells hLands hBarbasch in
theorem no_split (hn : ¬∃ g b, Split xs (required cv xs) g b) :
    IsEmpty P.model.U := by
  have hz := (count_eq h).trans (TypeA.no_split hs hn pq)
  exact ⟨fun u ↦ have : Nonempty P.model.U := ⟨u⟩; Nat.card_pos.ne' hz⟩

omit hACartans hVogan hLands hBarbasch in
theorem thm_7_5 (hg : Good cv xs) : ∃ f : P.model.U ≃ SignFixed (diagram xs hs) pq,
    ∀ u o, P.wf u = P.cl o ↔ f u = o :=
  P.wavefront_bijective (witness h).some hg (hTopCells.out _ h hg)

omit hVogan hTopCells hLands hBarbasch in
theorem eq_7_11 (hg : Good cv xs) :
    Nat.card P.model.U = Nat.card (UnitFixed (diagram xs hs) pq) ∧
    Nat.card P.model.U = Nat.card (SignFixed (diagram xs hs) pq) :=
  BMSZ.Counting.Symmetric.eq_7_11 (witness h).some.evaluation
    (hACartans.out _ h) P.positive hg

end Unitary

namespace Reduction
variable {J : Reduction}

omit hVogan in
theorem thm_2_16 (h : J ∈ D.reductions) (hf : Problem.unitary J.full ∈ D.typeA)
    (hg : Problem.unitary J.good ∈ D.typeA) :
    ∃ f : J.good.model.U ≃ J.full.model.U, ∀ x y, J.relates x y ↔ f x = y :=
  J.classify (Unitary.witness hf).some (Unitary.witness hg).some
    (hACartans.out _ hf) (hACartans.out _ hg)
    (hTopCells.out _ hg J.s.required_good)
    (hLands.out _ h) (hBarbasch.out _ h)

end Reduction

end BMSZ.Theory.A
