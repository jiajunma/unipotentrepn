import CombUnipotent.Theory.GoodDoubleMomentBox

/-! # Common exponential weights for the full and residual split signatures -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {s a u t : Signature} {κ : ℕ} {μ θ φ : ℝ}
    (h : Split s a u κ)

/-- A single open test sufficient for every intermediate degree,
including the smaller exact-sequence terms. -/
structure Budget (κ : ℕ) (μ θ φ : ℝ) : Prop where
  source : 0 ≤ θ
  middle : 0 ≤ φ
  second : φ < 2
  total : θ + φ < μ + κ + 1

theorem Budget.ordinary (w : Budget κ μ θ φ) : -(κ : ℝ) - 1 < μ := by
  obtain ⟨_,_,_,_⟩ := w
  linarith

theorem positive (hμ : -(κ : ℝ) - 1 < μ) :
    ∃ η : ℝ, 0 < η ∧ Budget κ μ η η := by
  have hq : 0 < μ + κ + 1 := by linarith
  let η := min 1 ((μ + κ + 1) / 3)
  have he : 0 < η := lt_min zero_lt_one (by linarith)
  have h₁ : η ≤ 1 := min_le_left _ _
  have h₂ : η ≤ (μ + κ + 1) / 3 := min_le_right _ _
  exact ⟨η,he,he.le,he.le,by linarith,by linarith⟩

include h

theorem main_window (w : Budget κ μ θ φ) : Window s a u μ θ φ := by
  obtain ⟨hθ,hφ,hs,ht⟩ := w
  constructor <;> simp only [h.first_gap,h.ambient_gap]
  all_goals cases e : s.kind <;> norm_num [Kind.delta,Kind.mult] <;> linarith

theorem smaller_window (w : Budget κ μ θ φ) (hc : s.kind = .Cstar)
    (ht : t.kind = .Cstar) (hn : t.dim + 2 = s.dim) : Window t a u μ θ φ := by
  obtain ⟨hd,he,_⟩ := h.smaller hc t ht hn w.ordinary
  rw [h.first_gap,hc] at hd
  norm_num at hd
  obtain ⟨hθ,hφ,hs,hu⟩ := w
  constructor
  · linarith
  · linarith
  · rw [ht]
    norm_num [Kind.delta,Kind.mult]
    linarith

end BMSZ.Theory.GoodDoubleMoment
