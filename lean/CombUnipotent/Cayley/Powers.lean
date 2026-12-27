import CombUnipotent.Cayley.Standard

/-! # Successive applications of iF to the highest vector -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Block
open StringSpace

variable {n : ℕ}

def lowerI (n : ℕ) : Module.End ℂ (Fin (n+1) → V) := I • lowering n

theorem below (x : Fin (n+1) → V) (k : ℕ) (j : Fin (n+1)) (h : j.val < k) :
    (lowerI n ^ k) x j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    cases j using Fin.cases
    · simp [lowerI]
    · rename_i i
      simp at h
      rw [lowerI,LinearMap.smul_apply,Pi.smul_apply,lowering_succ,← lowerI,ih i.castSucc h]
      simp

theorem bound (n : ℕ) : lowerI (V := V) n ^ (n+1) = 0 :=
  LinearMap.ext fun x ↦ funext fun j ↦ below x _ _ j.isLt

theorem off (x : V) (k : ℕ) (j : Fin (n+1)) (h : k ≠ j.val) :
    (lowerI n ^ k) (slot 0 x) j = 0 := by
  induction k generalizing j with
  | zero =>
    have hn : j ≠ 0 := fun e ↦ h (by rw [e]; rfl)
    simp [slot,hn]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp]
    cases j using Fin.cases
    · simp [lowerI]
    · rename_i i
      rw [lowerI,LinearMap.smul_apply,Pi.smul_apply,lowering_succ,← lowerI,
        ih i.castSucc (by simpa using h)]
      simp

def alpha (j : Fin (n+1)) : ℂ :=
  I^j.val * ((n.factorial:ℂ) / j.rev.val.factorial)

theorem alpha_succ (i : Fin n) :
    (i.succ.val.factorial:ℂ) * alpha i.succ =
    I * (factor i * ((i.castSucc.val.factorial:ℂ) * alpha i.castSucc)) := by
  have h : (i.rev.val : ℂ) + 1 = (n : ℂ) - i.val := by
    rw [Fin.val_rev,Nat.cast_sub (by omega)]
    push_cast
    ring
  have hu : (i.rev.val : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i.rev.val
  simp only [alpha,Fin.val_succ,Fin.val_castSucc,Fin.rev_succ,Fin.rev_castSucc,
    Nat.factorial_succ,pow_succ,factor]
  push_cast
  rw [← h]
  field_simp

theorem diagonal (x : V) (j : Fin (n+1)) :
    (lowerI n ^ j.val) (slot 0 x) j = ((j.val.factorial:ℂ) * alpha j) • x := by
  suffices ∀ k, ∀ i : Fin (n+1), i.val = k →
      (lowerI n ^ k) (slot 0 x) i = ((i.val.factorial:ℂ) * alpha i) • x from this _ _ rfl
  intro k
  induction k with
  | zero =>
    rintro ⟨_|k,hk⟩ h
    · have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      change (lowerI n ^ 0) (slot 0 x) 0 = ((Nat.factorial 0:ℂ) * alpha (0:Fin (n+1))) • x
      simp [alpha,slot,hn]
    · cases h
  | succ k ih =>
    intro i h
    cases i using Fin.cases
    · cases h
    · rename_i i
      rw [pow_succ',mul_apply_eq_comp,lowerI,LinearMap.smul_apply,Pi.smul_apply,
        lowering_succ,← lowerI,ih i.castSucc (by simpa using h),smul_smul,smul_smul,alpha_succ,mul_assoc]

end Block

end BMSZ.Cayley
