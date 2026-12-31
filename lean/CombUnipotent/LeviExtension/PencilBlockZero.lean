import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The zero residual column vanishes after one further application of X -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)

/-- The zero residual column vanishes after one further application of X. -/
theorem pencil_block_zero (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (h : ∀ u, (X ^ (n+1+2)) (e u) = z^2 • (X ^ (n+1)) (e u)) (u : U) :
    X (pencilBlockResidual X e (n+1) z 0 u) = 0 := by
  have hrev : (0 : Fin (n + 1)).rev.val = n := by
    rw [Fin.rev_zero, Fin.val_last]
  simp only [pencilBlockResidual, LinearMap.comp_apply, hrev,
    LinearMap.sub_apply, LinearMap.smul_apply]
  rw [map_sub, map_smul]
  have hpow : ∀ (m : ℕ) (w : V), X ((X ^ m) w) = (X ^ (m + 1)) w := by
    intro m w
    rw [pow_succ']
    rfl
  rw [hpow (n + 2) (e u), hpow n (e u)]
  have hn : n + 2 + 1 = n + 1 + 2 := by
    omega
  rw [hn, h u, sub_self]

end BMSZ.Theory.LeviExtension.Effective
