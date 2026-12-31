import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # Applying X shifts the residual exponents by one -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- Applying X shifts the residual exponents by one. -/
theorem pencil_block_action (j : Fin n) (u : U) :
    X (pencilBlockResidual X e (n + 1) z j.succ u) =
      pencilBlockResidual X e (n + 1) z j.castSucc u := by
  have h₁ : (j.succ).rev.val = j.rev.val := by
    simp [Fin.rev_succ]
  have h₂ : (j.castSucc).rev.val = j.rev.val + 1 := by
    simp [Fin.rev_castSucc]
  simp only [pencilBlockResidual, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, h₁, h₂]
  rw [map_sub X, map_smul X]
  have hp (m : ℕ) : X ((X ^ m) (e u)) = (X ^ (m + 1)) (e u) := by
    rw [pow_succ', Module.End.mul_apply]
  rw [hp (j.rev.val + 2), hp j.rev.val]

end BMSZ.Theory.LeviExtension.Effective
