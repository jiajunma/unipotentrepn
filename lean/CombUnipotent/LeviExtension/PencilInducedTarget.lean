import CombUnipotent.LeviExtension.PencilLimitNormalized
import CombUnipotent.LeviExtension.PencilLimitRight
import CombUnipotent.LeviExtension.PencilLimitLeft
import CombUnipotent.LeviExtension.PencilLimitGrading
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.Orbit.LiftTerms

/-! # Compute the first two entries in the non-le branch -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {κ : Kind} {k : ℕ} {U Y W F A : SYD} {a b c : Signs} {δ : Bool}

/-- Compute the first two entries in the non-le branch. -/
theorem pencil_induced_target (hu : k < rows Y) (ho : oddFree κ = true) : SYD.value (term κ k Y a) 0 = a ∧ SYD.value (term κ k Y a) 1 = (0, 0) := by
  have hrows : ¬ rows Y ≤ k := not_le.mpr hu
  have hcr : changeRows κ k (rows Y) a = ⟨a, (0, 0), a⟩ := by
    simp only [changeRows, if_neg hrows, if_pos ho]
  have hterm : term κ k Y a = a :: (0, 0) :: (hd Y - a) :: Y.tail := by
    unfold term
    rw [hcr] <;> rfl
  constructor
  · rw [hterm, value_zero] <;> rfl
  · rw [hterm]
    change SYD.value (a :: (0, 0) :: (hd Y - a) :: Y.tail) (0 + 1) = (0, 0)
    rw [value_succ, value_zero] <;> rfl

end BMSZ.Theory.LeviExtension.Effective
