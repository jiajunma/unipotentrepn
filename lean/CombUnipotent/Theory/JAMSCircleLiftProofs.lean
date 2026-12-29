import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The compact rotation group associated with a periodic homomorphism -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open AddCircle MeasureTheory Set
open scoped Real

theorem periodic_circle_product (T : ℝ) [Fact (0 < T)] {G : Type*} [Group G] (f : ℝ → G)
    (h : ∀ s t, f (s + t) = f s * f t) (g : AddCircle T → G)
    (hg : ∀ t : ℝ, g (t : AddCircle T) = f t) (s t : AddCircle T) :
    g (s + t) = g s * g t := by
  obtain ⟨a, rfl⟩ : ∃ a : ℝ, (a : AddCircle T) = s := Quotient.exists_rep s
  obtain ⟨b, rfl⟩ : ∃ b : ℝ, (b : AddCircle T) = t := Quotient.exists_rep t
  rw [← AddCircle.coe_add, hg, hg, hg, h]

end BMSZ.Theory.Paper.JAMS.RankTwo
