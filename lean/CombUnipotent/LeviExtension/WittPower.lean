import CombUnipotent.Orbit.LeviDiagonal

/-! # Recovering the split part in an arbitrary complex algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase

variable {A : Type} [Ring A] {a y : A}

theorem orthogonal_pow (ha : a * y = 0) (hy : y * a = 0) (r : ℕ) :
    (a + y) ^ (r+1) = a ^ (r+1) + y ^ (r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h₁ : a ^ (r+1) * y = 0 := by rw [pow_succ,mul_assoc,ha,mul_zero]
    have h₂ : y ^ (r+1) * a = 0 := by rw [pow_succ,mul_assoc,hy,mul_zero]
    rw [pow_succ,ih,mul_add,add_mul,add_mul,h₁,h₂,add_zero,zero_add,
      pow_succ a (r+1),pow_succ y (r+1)]

theorem cubic_odd (ha : a ^ 3 = a) {m : ℕ} (hm : Even m) : a ^ (m+1) = a := by
  obtain ⟨r,rfl⟩ := hm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show r+1+(r+1)+1 = r+r+1+2 by omega,pow_add,ih,← pow_succ',ha]

variable [Algebra ℂ A]

/-- A polynomial in the total symbol and the inverse scalar. The exponent
can be enlarged to account for nilpotent layers of the source module. -/
def splitPower (s : ℂ) (m : ℕ) (x : A) := (s⁻¹)^(m+1) • x^(m+1)

theorem splitPower_eq (ha : a ^ 3 = a) (hl : a * y = 0) (hr : y * a = 0)
    {m : ℕ} (hm : Even m) (hy : y ^ (m+1) = 0) {s : ℂ} (hs : s ≠ 0) :
    splitPower s m (s • a + y) = a := by
  have h₁ : (s • a) * y = 0 := by rw [smul_mul_assoc,hl,smul_zero]
  have h₂ : y * (s • a) = 0 := by rw [mul_smul_comm,hr,smul_zero]
  rw [splitPower,orthogonal_pow h₁ h₂,hy,add_zero,smul_pow,cubic_odd ha hm,
    smul_smul,← mul_pow,inv_mul_cancel₀ hs,one_pow,one_smul]

theorem residual_eq (ha : a ^ 3 = a) (hl : a * y = 0) (hr : y * a = 0)
    {m : ℕ} (hm : Even m) (hy : y ^ (m+1) = 0) {s : ℂ} (hs : s ≠ 0) :
    (s • a + y) - s • splitPower s m (s • a + y) = y := by
  rw [splitPower_eq ha hl hr hm hy hs,add_sub_cancel_left]

end BMSZ.Theory.LeviExtension.CompactBase
