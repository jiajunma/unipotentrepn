import CombUnipotent.AC.OrbitReading

/-! # Index of a submodule inclusion
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    (hz : ∀ (X : ModuleCat.{0} R), Subsingleton X → v X = 0)
    {M : Type} [AddCommGroup M] [Module R M]

include hz in
theorem index_inclusion (U : Submodule R M) :
    index v U.subtype = v (ModuleCat.of R (M ⧸ U)) := by
  unfold index
  rw [Submodule.range_subtype, Submodule.ker_subtype]
  have hbot : Subsingleton (↥(⊥ : Submodule R U)) :=
    Submodule.subsingleton_iff_eq_bot.mpr rfl
  rw [hz (ModuleCat.of R (⊥ : Submodule R U)) hbot, sub_zero]

end BMSZ.AC.Orbit
