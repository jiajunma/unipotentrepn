import CombUnipotent.Analysis.HeisenbergEstimate

/-! # When does the printed product estimate hold? -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped InnerProductSpace

variable {l : ℕ}
open Implementer

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Type*} [TopologicalSpace K]
  {n m c z z' : ℕ} {t : G → Coord n} {r : G → Coord m}
  {A : Oscillator G l}

namespace Oscillator

def separated (c z z' : ℕ) (t : Coord n) (r : Coord m) :=
  psi c t ^ (2*c*m + z') * psi c r ^ (2*c*n + z)

def overhead (c z z' n m : ℕ) : ℝ :=
  (2*c*m + z' : ℕ) * ((c:ℝ) * n * log 2) + (2*c*n + z : ℕ) * ((c:ℝ) * m * log 2)

theorem separated_pos (c z z' : ℕ) (x : Coord n) (y : Coord m) :
    0 < separated c z z' x y := mul_pos (pow_pos (psi_pos _ _) _) (pow_pos (psi_pos _ _) _)

theorem log_gap (c z z' : ℕ) (x : Coord n) (y : Coord m) :
    let d := log (rate c z z' x y) - log (separated c z z' x y)
    d ≤ (c:ℝ)^2 * mixed x y ∧ (c:ℝ)^2 * mixed x y ≤ d + overhead c z z' n m := by
  have hx := log_psi_bounds (Nat.cast_nonneg c) x
  have hy := log_psi_bounds (Nat.cast_nonneg c) y
  have hX := mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg (α := ℝ) (2*c*m+z'))
  have hY := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg (α := ℝ) (2*c*n+z))
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*c*m+z')) hx.1
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*c*n+z)) hy.1
  simp only [rate,separated,overhead,joint,log_exp,log_mul
    (pow_ne_zero _ (psi_pos _ _).ne') (pow_ne_zero _ (psi_pos _ _).ne'),log_pow]
  constructor <;> linarith

theorem printed_iff [CompactSpace K] (D : CartanFrames K A c z z' t r) (hc : 0 < c) :
    (∃ p q : Seminorm ℂ (Model l), Continuous p ∧ Continuous q ∧
      CoeffBound A.coeff p q (fun g ↦ separated c z z' (t g) (r g))) ↔
    BddAbove (Set.range fun g ↦ mixed (t g) (r g)) := by
  rw [bound_iff D]
  constructor
  · rintro ⟨C,hC,h⟩
    have hc' : 0 < C := pos_of_mul_pos_left
      ((exp_pos _).trans_le (h 1)) (separated_pos _ _ _ _ _).le
    refine ⟨(log C + overhead c z z' n m)/(c:ℝ)^2,?_⟩
    rintro _ ⟨g,rfl⟩
    have h₀ := log_le_log (show 0 < rate c z z' (t g) (r g) from exp_pos _) (h g)
    rw [log_mul hc'.ne' (separated_pos _ _ _ _ _).ne'] at h₀
    rw [le_div_iff₀ (by positivity)]
    linarith [(log_gap c z z' (t g) (r g)).2]
  · rintro ⟨B,hB⟩
    refine ⟨exp ((c:ℝ)^2 * B),(exp_pos _).le,fun g ↦ ?_⟩
    rw [← log_le_log_iff (show 0 < rate c z z' (t g) (r g) from exp_pos _)
      (mul_pos (exp_pos _) (separated_pos _ _ _ _ _)),
      log_mul (exp_pos _).ne' (separated_pos _ _ _ _ _).ne',log_exp]
    have he : mixed (t g) (r g) ≤ B := hB (Set.mem_range_self g)
    linarith [(log_gap c z z' (t g) (r g)).1,mul_le_mul_of_nonneg_left he (sq_nonneg (c:ℝ))]

end Oscillator
end BMSZ.Analysis.Heisenberg
