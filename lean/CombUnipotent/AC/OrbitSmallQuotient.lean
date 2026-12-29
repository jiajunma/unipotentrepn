import CombUnipotent.AC.OrbitReading

/-! # Removing a small submodule preserves the restriction
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {S : ModuleCat.{0} R → Prop}
    (hz : ∀ (X : ModuleCat.{0} R), Subsingleton X → S X)
    {M : Type} [AddCommGroup M] [Module R M]

include hz in
theorem away_proj (U : Submodule R M) (hu : S (ModuleCat.of R U)) :
  away S U.mkQ := by
  constructor
  · rw [Submodule.ker_mkQ]
    exact hu
  · rw [LinearMap.range_eq_top.mpr U.mkQ_surjective]
    exact hz _ inferInstance

include hz in
theorem away_iso {N : Type} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
  away S e.toLinearMap := by
  constructor
  · rw [LinearMap.ker_eq_bot.mpr e.injective]
    exact hz _ (Submodule.subsingleton_iff_eq_bot.mpr rfl)
  · rw [LinearMap.range_eq_top.mpr e.surjective]
    exact hz _ inferInstance

end BMSZ.AC.Orbit
