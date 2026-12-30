import CombUnipotent.LeviExtension.LaurentShift
import CombUnipotent.LeviExtension.LaurentSectionValue
import CombUnipotent.LeviExtension.LaurentShiftUp

/-! # One-step backward relation in the quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- One-step backward relation in the quotient. -/
theorem laurent_shift_down (c : Ω) (hc : c ≠ 0) :
    let S := laurentShift Ω U
    let T := S - c • (LinearMap.id : End Ω (ℤ →₀ U))
    let R := LinearMap.range T
    let q := Submodule.mkQ R
    ∀ (i : ℤ) (u : U),
      q (Finsupp.single i u) = c⁻¹ • q (Finsupp.single (i + 1) u) := by
  dsimp only
  intro i u
  have h := laurent_shift_up (Ω := Ω) (U := U) c
  dsimp only at h
  have h' := congrArg (fun x => c⁻¹ • x) (h i u)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
  exact h'.symm

end BMSZ.Theory.LeviExtension.Effective
