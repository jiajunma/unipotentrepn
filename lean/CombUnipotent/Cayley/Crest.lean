import CombUnipotent.Cayley.Powers
import CombUnipotent.Moment.Peak

/-! # Coordinates and Cartan phase of the transformed highest line -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Block
open StringSpace

variable {n : ℕ}

local instance ratEnd : Algebra ℚ (Module.End ℂ V) := Algebra.restrictScalars ℚ ℂ _

def crest (n : ℕ) : V →ₗ[ℂ] (Fin (n+1) → V) :=
  exponential (lowerI n) ∘ₗ slot 0

theorem coords (x : V) (j : Fin (n+1)) :
    crest n x j = alpha j • x := by
  have hs (q:ℚ) (a : Module.End ℂ (Fin (n+1) → V)) : q • a = (q:ℂ) • a := rfl
  rw [crest,comp_apply,exponential,IsNilpotent.exp_eq_sum (bound n),LinearMap.sum_apply,
    Finset.sum_apply,Finset.sum_eq_single_of_mem j.val (Finset.mem_range.mpr j.isLt)]
  · have h : (j.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [hs,LinearMap.smul_apply,Pi.smul_apply,diagonal,smul_smul]
    push_cast
    rw [inv_mul_cancel_left₀ h]
  · intro k _ hk
    rw [hs,LinearMap.smul_apply,Pi.smul_apply,off x k j hk,smul_zero]

theorem phase_pow (j : Fin (n+1)) :
    I^n * I^j.val = (-1:ℂ)^j.val * I^j.rev.val := by
  rw [← pow_add,← I_sq,← pow_mul,← pow_add,Fin.val_rev]
  congr 1
  omega

theorem phase_relation (j : Fin (n+1)) :
    coef j * alpha j.rev = phase ((-1:ℂ)^n) * alpha j := by
  have h : (j.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [coef,weight,ratio,alpha,alpha,Fin.rev_rev,← Moment.Strings.high_phase,
    mul_mul_mul_comm (I^n)]
  push_cast
  rw [phase_pow j]
  field_simp

theorem phase_crest (D : ClassicalSpace V) (x : V) :
    L D n (crest n x) = phase ((-1:ℂ)^n) • crest n (D.L x) := by
  ext j
  rw [apply_L,coords,map_smul,smul_smul,phase_relation,Pi.smul_apply,coords,smul_smul]

end Block

end BMSZ.Cayley
