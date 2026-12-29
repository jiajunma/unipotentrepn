import CombUnipotent.AC.OrbitReading

/-! # Vanishing on an extension
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] (J : Submonoid R) {M : Type} [AddCommGroup M] [Module R M] (U : Submodule R M)

theorem vanish_extension (hu : ∀ x : U, ∃ r ∈ J, r • x = 0)
    (hq : ∀ y : M ⧸ U, ∃ r ∈ J, r • y = 0) :
  ∀ x : M, ∃ r ∈ J, r • x = 0 := by
  intro x
  obtain ⟨r, hrJ, hr⟩ := hq (U.mkQ x)
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hr
  obtain ⟨s, hsJ, hs⟩ := hu ⟨r • x, hr⟩
  refine ⟨s * r, mul_mem hsJ hrJ, ?_⟩
  rw [mul_smul]
  exact congrArg Subtype.val hs

end BMSZ.AC.Orbit
