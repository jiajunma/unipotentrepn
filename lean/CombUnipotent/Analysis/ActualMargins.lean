import CombUnipotent.Analysis.RootDensity
import CombUnipotent.Analysis.Double
import CombUnipotent.Analysis.RadialPolynomial

/-!
# Discrete margins for actual signatures in Proposition 7.4

The input and output have the same Howe-dual kind, hence their total
dimension is even. The correction to the mixed estimate is automatic
except at the smallest positive quaternionic margin.
-/

noncomputable section
namespace BMSZ.Analysis.ActualMargins
open RootDensity

variable (s a b : Signature)

def first (μ : ℝ) : ℝ := μ + s.dim - a.kind.nu a.dim

def second : ℝ := (a.dim : ℝ) + b.dim - 2 * s.kind.nu s.dim

theorem rank_zero (h : s.kind.nu s.dim < 0) : s.rank = 0 := by
  apply RadialPolynomial.rank_zero_of_negative_nu s.kind _ h
  rw [← s.copies_eq]
  exact_mod_cast s.weight_bound

theorem dim_parity : s.dim % 2 = if s.kind = .B then 1 else 0 := by
  obtain ⟨k,p,q,h⟩ := s
  cases k <;> simp [Valid,Signature.dim] at h ⊢ <;> omega

/-- For an actual dual pair, the parity obstruction in (6.10) is exact. -/
theorem parity_extra (ha : a.kind = s.kind.dual) :
    a.kind.nu a.dim ≤ s.dim ↔ a.kind.nu a.dim + a.kind.extra ≤ s.dim := by
  have hx := dim_parity a
  have hy := dim_parity s
  rw [ha] at hx ⊢
  cases h : s.kind <;> rw [h] at hx hy <;>
    norm_num [Kind.dual,Kind.nu,Kind.extra] at hx hy ⊢ <;>
    constructor <;> intro h' <;> try linarith
  · have hn : a.dim ≤ s.dim + 2 := by
      exact_mod_cast (show (a.dim : ℝ) ≤ s.dim + 2 by linarith)
    have hu : (a.dim : ℝ) ≤ s.dim + 1 := by
      exact_mod_cast (show a.dim ≤ s.dim + 1 by omega)
    linarith
  · have hn : a.dim ≤ s.dim + 3 := by
      exact_mod_cast (show (a.dim : ℝ) ≤ s.dim + 3 by linarith)
    have hu : (a.dim : ℝ) ≤ s.dim + 2 := by
      exact_mod_cast (show a.dim ≤ s.dim + 2 by omega)
    linarith
  · have hn : a.dim ≤ s.dim + 1 := by
      exact_mod_cast (show (a.dim : ℝ) ≤ s.dim + 1 by linarith)
    have hu : (a.dim : ℝ) ≤ s.dim := by
      exact_mod_cast (show a.dim ≤ s.dim by omega)
    exact_mod_cast hu
  · have hu : (a.dim : ℝ) ≤ s.dim := by exact_mod_cast h'
    linarith

theorem even_sum (he : a.kind = b.kind) : ∃ k : ℕ, a.dim + b.dim = 2*k := by
  have ha := dim_parity a
  have hb := dim_parity b
  rw [he] at ha
  exact ⟨(a.dim + b.dim)/2,by omega⟩

theorem nu_integral : ∃ z : ℤ, s.kind.nu s.dim = z := by
  cases s.kind
  · exact ⟨(s.dim : ℤ) - 2,by simp [Kind.nu]⟩
  · exact ⟨s.dim,by simp [Kind.nu]⟩
  · exact ⟨(s.dim : ℤ) - 2,by simp [Kind.nu]⟩
  · exact ⟨s.dim,by simp [Kind.nu]⟩
  · exact ⟨(s.dim : ℤ) - 1,by simp [Kind.nu]⟩
  · exact ⟨(s.dim : ℤ) - 3,by simp [Kind.nu]⟩

theorem positive_even (hab : a.kind = b.kind) (he : 0 < second s a b) :
    ∃ k : ℕ, second s a b = 2*((k : ℝ)+1) := by
  obtain ⟨k,hk⟩ := even_sum a b hab
  obtain ⟨z,hz⟩ := nu_integral s
  have hs : (a.dim : ℝ) + b.dim = 2*(k : ℝ) := by exact_mod_cast hk
  have heq : second s a b = 2 * (((k : ℤ) - z : ℤ) : ℝ) := by
    unfold second
    rw [hs,hz]
    push_cast
    ring
  have hpos : 0 < (k : ℤ) - z := by
    have h' : 0 < (((k : ℤ) - z : ℤ) : ℝ) := by linarith
    exact_mod_cast h'
  refine ⟨((k : ℤ)-z-1).toNat,?_⟩
  rw [heq]
  congr 1
  exact_mod_cast (show (k : ℤ)-z = (((k : ℤ)-z-1).toNat : ℤ) + 1 by omega)

theorem gap (hab : a.kind = b.kind) (he : 0 < second s a b) :
    second s a b = 2 ∨ 4 ≤ second s a b := by
  obtain ⟨k,hk⟩ := positive_even s a b hab he
  by_cases h : k = 0
  · left
    norm_num [hk,h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    right
    linarith

/-- The exact exceptional range for the numerical mixed inequality.
This tests the estimate and makes no converse claim for individual coefficients. -/
theorem proposition_7_4 (ha : a.kind = s.kind.dual) (hb : b.kind = s.kind.dual)
    {μ : ℝ} (hd : 0 < first s a μ) (he : 0 < second s a b) :
    (¬ s.kind.delta < first s a μ + second s a b) ↔
      (s.kind = .Cstar ∨ s.kind = .Dstar) ∧ second s a b = 2 ∧ first s a μ ≤ 2 := by
  have hgap := gap s a b (ha.trans hb.symm) he
  cases s.kind <;> norm_num [Kind.delta,Kind.mult] <;>
    rcases hgap with h|h <;> first | linarith | (constructor <;> intro h' <;>
      first | linarith | exact ⟨h,by linarith⟩)

end BMSZ.Analysis.ActualMargins
