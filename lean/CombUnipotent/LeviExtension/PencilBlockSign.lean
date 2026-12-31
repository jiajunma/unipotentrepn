import CombUnipotent.LeviExtension.PencilBlockMatrix

/-! # The two exponents differ from j.val by even numbers -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (X : End ℂ V) (e : U →ₗ[ℂ] V) (n : ℕ) (z : ℂ)
    (S : End ℂ V) (D : End ℂ U)

/-- The two exponents differ from j.val by even numbers. -/
theorem pencil_block_sign (j : Fin n) : ((-1 : ℂ) ^ (j.rev.val + 2 + (n + 1)) = (-1 : ℂ) ^ j.val) ∧ ((-1 : ℂ) ^ (j.rev.val + (n + 1)) = (-1 : ℂ) ^ j.val) := by
  have hj := j.isLt
  have hrev : j.rev.val + j.val + 1 = n := by
    rw [Fin.val_rev]
    omega
  have h1 : j.rev.val + 2 + (n + 1) = j.val + 2 * (j.rev.val + 2) := by
    omega
  have h2 : j.rev.val + (n + 1) = j.val + 2 * (j.rev.val + 1) := by
    omega
  have hpow (k : ℕ) : (-1 : ℂ) ^ (j.val + 2 * k) = (-1 : ℂ) ^ j.val := by
    rw [pow_add, pow_mul]
    have hsq : (-1 : ℂ) ^ 2 = 1 := by norm_num
    rw [hsq, one_pow, mul_one]
  constructor
  · rw [h1]
    exact hpow (j.rev.val + 2)
  · rw [h2]
    exact hpow (j.rev.val + 1)

end BMSZ.Theory.LeviExtension.Effective
