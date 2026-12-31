import CombUnipotent.LeviExtension.PencilBlockMatrix
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Dimensions agree after the product and finite-function expansions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    {n : ℕ} (i : Fin (n+1)) (z : ℂ)

/-- Dimensions agree after the product and finite-function expansions. -/
theorem pencil_block_dimension {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ} :
    finrank ℂ ((V × V) × (Fin n → V)) = finrank ℂ (Fin (n+2) → V) := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype] <;> ring

end BMSZ.Theory.LeviExtension.Effective
