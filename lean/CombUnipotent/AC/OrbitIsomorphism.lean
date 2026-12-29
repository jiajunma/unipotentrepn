import CombUnipotent.AC.OrbitReading

/-! # Index of a global linear equivalence
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    (hz : ∀ (X : ModuleCat.{0} R), Subsingleton X → v X = 0)
    {M : Type} [AddCommGroup M] [Module R M]

include hz in
theorem index_equivalence {N : Type} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    index v e.toLinearMap = 0 := by
  unfold index
  rw [LinearMap.ker_eq_bot.mpr e.injective, LinearMap.range_eq_top.mpr e.surjective]
  exact sub_eq_zero.mpr ((hz (ModuleCat.of R (N ⧸ (⊤ : Submodule R N))) inferInstance).trans
    (hz (ModuleCat.of R (⊥ : Submodule R M)) (Submodule.subsingleton_iff_eq_bot.mpr rfl)).symm)

end BMSZ.AC.Orbit
