import CombUnipotent.Analysis.IntegralMarkGrade

/-! # Determinant probes of a primitive orthogonal factor -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}


/-- A test element has determinant -1 on just one primitive factor.
The index m means strings of length m+1. -/
structure Probe (C : ClassicalSpace V) (e : Module.End ℂ V) (g : V ≃ₗ[ℂ] V)
    (m : ℕ) (b : ℂ) : Prop extends Central C e g where
  sign : b = 1 ∨ b = -1
  test : ∀ n a, row C e g n a = if n = m ∧ a = b then -1 else 1

namespace Probe

variable {m : ℕ} {b : ℂ} (u : Probe C e g m b)
include u

theorem deep (he : e ∈ C.p) (hn : IsNilpotent e) {n : ℕ} (h : m < n) :
    ∀ a : ℂ, a*a = 1 → band C e g n a = 1 ∧ sheet C e g n a = 1 := by
  obtain ⟨d,hd⟩ := hn
  have hm : ∀ r n, d ≤ n + r → m < n → ∀ a : ℂ, a*a = 1 →
      band C e g n a = 1 ∧ sheet C e g n a = 1 := by
    intro r
    induction r with
    | zero =>
      intro j hj _ a _
      have hz : e^j = 0 := pow_eq_zero_of_le (by omega) hd
      exact ⟨trivial_band _ _ hz _,trivial_sheet _ _ hz _⟩
    | succ r ih =>
      intro j hj h' a ha
      have hb := (ih (j+1) (by omega) (by omega) a ha).1
      have hs := (ih (j+1) (by omega) (by omega) (-a) (by simpa using ha)).2
      rw [u.toCentral.sheet_step he j ha,u.toCentral.band_step,u.test,
        ite_eq_right (by omega : ¬ (j = m ∧ a = b)),hb,hs,one_mul,one_mul]
      exact ⟨rfl,rfl⟩
  exact hm d n (by omega) h

theorem band_at (he : e ∈ C.p) (hn : IsNilpotent e) {n : ℕ} (h : n ≤ m)
    (a : ℂ) (ha : a*a = 1) : band C e g n a = if a = b then -1 else 1 := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [u.toCentral.band_step,u.test,(u.deep he hn (Nat.lt_succ_self _) a ha).1]
    simp
  | of_succ n h ih =>
    rw [u.toCentral.band_step,u.test,ite_eq_right (by omega : ¬ (n = m ∧ a = b)),ih,one_mul]

theorem even_tail (he : e ∈ C.p) (hn : IsNilpotent e) (n r : ℕ) (h : n + 2*r = m+1) :
    sheet C e g n 1 = (-1)^r := by
  induction r generalizing n with
  | zero => rw [pow_zero]; exact (u.deep he hn (by omega : m < n) 1 (by simp)).2
  | succ r ih =>
    rw [u.toCentral.sheet_step he n (show (1:ℂ)*1 = 1 by simp),
      u.toCentral.sheet_step he (n+1) (show (-1:ℂ)*(-1) = 1 by simp),neg_neg,
      ih _ (by omega),u.band_at he hn (by omega : n ≤ m) 1 (by simp),
      u.band_at he hn (by omega : n+1 ≤ m) (-1) (by simp),pow_succ']
    rcases u.sign with rfl|rfl <;> norm_num

/-- The target-side determinant in C or M, for an even-length row. -/
theorem even_grade (he : e ∈ C.p) (hn : IsNilpotent e) (hm : m % 2 = 1) :
    gradeDet C g 1 = (-1)^((m+1)/2) := by
  rw [← sheet_zero C e]
  exact u.even_tail he hn _ _ (by omega)

/-- The surviving grade in a source paired with B or D, for an odd-length target row. -/
theorem odd_image (he : e ∈ C.p) (hn : IsNilpotent e) (hm : m % 2 = 0) :
    sheet C e g 1 1 = (-1)^(m/2) :=
  u.even_tail he hn _ _ (by omega)

end Probe

end BMSZ.ClassicalSpace.PolarOrbit
