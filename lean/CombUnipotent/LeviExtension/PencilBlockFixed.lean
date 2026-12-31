import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The phase relation holds for every power -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (S : End ℂ V) (D : End ℂ U)

/-- The phase relation holds for every power. -/
theorem pencil_block_fixed (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ) (S : End ℂ V) (D : End ℂ U) (hx : ∀ v : V, S (X v) = - X (S v)) (he : ∀ u : U, S (e u) = ((-1 : ℂ) ^ (n+1)) • e (D u)) (k : ℕ) (u : U) : S ((X ^ k) (e u)) = ((-1 : ℂ) ^ (k+(n+1))) • ((X ^ k) (e (D u))) := by
  induction k with
  | zero =>
      simpa using he u
  | succ k ih =>
      have hp : ∀ v : V, (X ^ (k + 1)) v = X ((X ^ k) v) := by
        intro v
        rw [pow_succ']
        rfl
      rw [hp (e u), hp (e (D u)), hx, ih, map_smul, Nat.succ_add, pow_succ]
      simp

end BMSZ.Theory.LeviExtension.Effective
