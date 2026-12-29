import CombUnipotent.AC.OrbitReading

/-! # Index of a quotient map
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}
    (hz : ∀ (X : ModuleCat.{0} R), Subsingleton X → v X = 0)
    {M : Type} [AddCommGroup M] [Module R M]

include hz in
theorem index_projection (U : Submodule R M) :
    index v U.mkQ = -v (ModuleCat.of R U) := by
  unfold index
  rw [Submodule.ker_mkQ, LinearMap.range_eq_top.mpr U.mkQ_surjective,
    hz (ModuleCat.of R ((M ⧸ U) ⧸ (⊤ : Submodule R (M ⧸ U)))) inferInstance, zero_sub]

end BMSZ.AC.Orbit
