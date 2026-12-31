import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Evaluate the coproductions and finite sum defining the pencil block matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Evaluate the coproductions and finite sum defining the pencil block matrix. -/
theorem pencil_block_evaluation (a b : U) (w : Fin n → U) :
    pencilBlockMatrix X e n z ((a, b), w) =
      pencilBlockRight X e n z a + pencilBlockLeft X e n z b +
        ∑ j : Fin n, pencilBlockResidual X e n z j (w j) := by
  simp only [pencilBlockMatrix, LinearMap.coprod_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

end BMSZ.Theory.LeviExtension.Effective
