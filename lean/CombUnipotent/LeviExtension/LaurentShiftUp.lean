import Mathlib.LinearAlgebra.Quotient.Basic
import CombUnipotent.LeviExtension.LaurentShiftSingle

/-! # One-step forward relation in the quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {Ω U : Type} [Field Ω] [AddCommGroup U] [Module Ω U]

/-- One-step forward relation in the quotient. -/
theorem laurent_shift_up (c : Ω) :
    let S := laurentShift Ω U
    let T := S - c • (LinearMap.id : End Ω (ℤ →₀ U))
    let R := LinearMap.range T
    let q := Submodule.mkQ R
    ∀ (i : ℤ) (u : U),
      q (Finsupp.single (i + 1) u) = c • q (Finsupp.single i u) := by
  dsimp only
  intro i u
  have hT :
      (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U)))
          (Finsupp.single i u) =
        Finsupp.single (i + 1) u - c • Finsupp.single i u := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      (laurent_shift_single (Ω := Ω) (U := U) c i u).1]
  have hmem :
      Finsupp.single (i + 1) u - c • Finsupp.single i u ∈
        LinearMap.range
          (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) :=
    ⟨_, hT⟩
  have hz :
      Submodule.mkQ
          (LinearMap.range
            (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))))
          (Finsupp.single (i + 1) u - c • Finsupp.single i u) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact hmem
  rw [map_sub, map_smul] at hz
  exact sub_eq_zero.mp hz

end BMSZ.Theory.LeviExtension.Effective
