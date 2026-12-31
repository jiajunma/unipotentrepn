import CombUnipotent.Theory.Exhaust
import CombUnipotent.CountingProof.PaperOvercount

/-! # Packet counts and the exact error of the unmatched diagrams -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

namespace Connected

variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {U : Type} {s : Kind} {xs : DualPart}
  {z : Signs} {i : Branch} (C : Connected D U xs s z i)

include C

/-- Corollary 8.7, using assignments on the actual boxes on each factor. -/
theorem paper_count (h : DualOrbit xs (root s)) :
    Nat.card U = Nat.card (Cells.Indices h z i) :=
  (C.paths h).trans (Nat.card_congr (Cells.branching h z i))

theorem support : Nonempty U ↔ Supported xs s z i := by
  rw [← count_positive_iff C.valid.1 C.valid.2 i,← C.count,Nat.card_pos_iff,
    and_iff_left C.finite]

/-- The printed conditions alone count too many parameters exactly on these packets. -/
theorem overcount (h : DualOrbit xs (root s)) :
    Nat.card U < Nat.card (Cells.Unmatched h z i) ↔
      Nonempty U ∧ bad xs s ≠ [] ∧ quaternionic s = false := by
  rw [C.count,C.support]
  exact Cells.overcount_iff h C.valid.2 i

theorem printed_nonempty (h : DualOrbit xs (root s)) :
    Nonempty (Cells.Unmatched h z i) ↔ Nonempty U :=
  (Cells.unmatched_nonempty h C.valid.2 i).trans C.support.symm

theorem no_injection (h : DualOrbit xs (root s)) (hu : Nonempty U)
    (hb : bad xs s ≠ []) (hq : quaternionic s = false)
    (f : Cells.Unmatched h z i → U) : ¬Function.Injective f := by
  have := C.finite
  exact fun hi ↦ ((C.overcount h).mpr ⟨hu,hb,hq⟩).not_ge (Nat.card_le_card_of_injective f hi)

/-- On corrected parameters either half of the bijection suffices for the other. -/
theorem exhaust_cells (h : DualOrbit xs (root s)) (f : Cells.Indices h z i → U) :
    Function.Bijective f ↔ Function.Injective f ∨ Function.Surjective f := by
  have := C.finite
  exact ⟨fun hf ↦ .inl hf.1, fun
    | .inl hi => (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,(C.paper_count h).symm⟩
    | .inr hs => (Nat.bijective_iff_surjective_and_card f).mpr ⟨hs,(C.paper_count h).symm⟩⟩

end Connected

end BMSZ.Theory
