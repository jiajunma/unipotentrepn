import CombUnipotent.LeviExtension.LaurentShift
import CombUnipotent.LeviExtension.LaurentSectionValue
import CombUnipotent.LeviExtension.LaurentShiftSingle

/-! # Evaluation intertwines shift with scalar multiplication -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- Evaluation intertwines shift with scalar multiplication. -/
theorem laurent_shift_value (c : Ω) (hc : c ≠ 0) :
    ∀ x : ℤ →₀ U, laurentSectionValue U c (laurentShift Ω U x) = c • laurentSectionValue U c x := by
  intro x
  refine Finsupp.induction_linear x ?_ ?_ ?_
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy, smul_add]
  · intro i u
    rw [(laurent_shift_single c i u).1,
      (laurent_shift_single c (i + 1) u).2,
      (laurent_shift_single c i u).2]
    calc
      c ^ (i + 1) • u = (c ^ i * c) • u := by rw [zpow_add₀ hc, zpow_one]
      _ = (c * c ^ i) • u := by rw [mul_comm (c ^ i) c]
      _ = c • (c ^ i • u) := by rw [mul_smul]

end BMSZ.Theory.LeviExtension.Effective
