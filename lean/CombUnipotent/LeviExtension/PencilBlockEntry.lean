import CombUnipotent.LeviExtension.PencilBlockEvaluation
import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Evaluation on the j-th single coordinate selects the residual term -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Evaluation on the j-th single coordinate selects the residual term. -/
theorem pencil_block_entry (j : Fin n) (u : U) :
    pencilBlockMatrix X e n z ((0, 0), Pi.single j u) = pencilBlockResidual X e n z j u := by
  classical
  simp only [pencilBlockMatrix, LinearMap.coprod_apply, map_zero, add_zero, zero_add,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero]
  · intro h
    exact (h (Finset.mem_univ j)).elim

end BMSZ.Theory.LeviExtension.Effective
