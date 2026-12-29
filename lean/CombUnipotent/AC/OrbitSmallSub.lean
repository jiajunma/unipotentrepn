import CombUnipotent.AC.OrbitReading

/-! # A submodule with small quotient agrees on the open set
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {S : ModuleCat.{0} R → Prop}
    (hz : ∀ (X : ModuleCat.{0} R), Subsingleton X → S X)
    {M : Type} [AddCommGroup M] [Module R M]

include hz in
theorem away_incl (U : Submodule R M) (hu : S (ModuleCat.of R (M ⧸ U))) :
  away S U.subtype := by
  constructor
  · rw [Submodule.ker_subtype]
    exact hz _ (Submodule.subsingleton_iff_eq_bot.mpr rfl)
  · rw [Submodule.range_subtype]
    exact hu

end BMSZ.AC.Orbit
