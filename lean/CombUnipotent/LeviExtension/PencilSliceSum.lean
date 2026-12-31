import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Slice rows are unchanged after accounting for the augmented head -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}
    {xs : DualPart} {o : Bool}

/-- Slice rows are unchanged after accounting for the augmented head. -/
theorem pencil_slice_sum {F : SYD} {δ : Bool} : rows (augment (if δ = false then SYD.value F 0 else (0,0)) F.tail.tail) = rows F.tail.tail + (if δ = false then (SYD.value F 0).1 + (SYD.value F 0).2 else 0) := by
  rw [rows_split (augment (if δ = false then SYD.value F 0 else (0, 0)) F.tail.tail),
    hd_augment, tail_augment, rows_split F.tail.tail]
  cases δ <;> simp [Prod.fst_add, Prod.snd_add] <;> omega

end BMSZ.Theory.LeviExtension.Effective
