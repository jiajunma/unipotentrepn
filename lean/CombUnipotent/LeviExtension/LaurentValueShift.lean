import CombUnipotent.LeviExtension.LaurentParameterKernel
import CombUnipotent.LeviExtension.LaurentSectionOnto

/-! # Transport the parameter operator difference through E -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {Ω V U : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup U] [Module Ω U]

/-- Transport the parameter operator difference through E. -/
theorem laurent_value_shift (E : V ≃ₗ[Ω] (ℤ →₀ U)) (T : End Ω V)
    (hT : ∀ x : V, E (T x) = laurentShift Ω U (E x)) (c : Ω) :
    ∀ x : V, E ((T - c • (LinearMap.id : End Ω V)) x) =
      (laurentShift Ω U - c • (LinearMap.id : End Ω (ℤ →₀ U))) (E x) := by
  intro x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hT]

end BMSZ.Theory.LeviExtension.Effective
