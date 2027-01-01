import CombUnipotent.CountingProof.HeckeCells

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

universe u
variable {B : Type u} {W : Type} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- Parity is sufficient for the complex sign. -/
theorem parity_exponent (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  calc
    (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2 + 2 * (n / 2)) := by
      rw [Nat.mod_add_div]
    _ = (-1 : ℂ) ^ (n % 2) * ((-1 : ℂ) ^ 2) ^ (n / 2) := by
      rw [pow_add, pow_mul]
    _ = (-1 : ℂ) ^ (n % 2) := by
      rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]

end BMSZ.Counting.Hecke
