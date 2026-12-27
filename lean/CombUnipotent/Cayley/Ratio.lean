import CombUnipotent.Orbit.NeutralForm

/-! # Cartan weights for a string with unit raising coefficients -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Block
open StringSpace

variable {n : ℕ}

/-- Normalization of the Hermitian metric in the divided power basis. -/
def ratio (j : Fin (n+1)) : ℝ := j.val.factorial / (j.rev.val.factorial : ℝ)

theorem positive (j : Fin (n+1)) : 0 < ratio j :=
  div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

theorem reciprocal (j : Fin (n+1)) : ratio j * ratio j.rev = 1 := by
  have h : (j.val.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have k : (j.rev.val.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [ratio,ratio,Fin.rev_rev]
  field_simp

theorem next (i : Fin n) :
    (ratio i.succ : ℂ) = factor i * ratio i.castSucc := by
  simp only [ratio, Fin.rev_succ, Fin.rev_castSucc,Fin.val_succ,Fin.val_castSucc,
    Nat.factorial_succ,ofReal_div,ofReal_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have h : ((i.rev.val : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.rev.val
  have h' : (i.rev.val : ℂ) + 1 = (n : ℂ) - i.val := by
    rw [Fin.val_rev,Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast
  rw [factor,← h']
  field_simp

def coef (j : Fin (n+1)) : ℂ := weight j * ratio j

theorem coef_prod (j : Fin (n+1)) : coef j * coef j.rev = (-1)^n := by
  rw [coef,coef,mul_mul_mul_comm,StringSpace.prod,← ofReal_mul,reciprocal,ofReal_one,mul_one]

theorem coef_succ (i : Fin n) : coef i.succ = -(factor i * coef i.castSucc) := by
  rw [coef,coef,next,step]
  ring

theorem coef_real (i : Fin (n+1)) : conj (coef i) = coef i := by
  simp [coef,weight]

end Block

end BMSZ.Cayley
