import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Evaluate the indicator-weighted sum at j -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ℕ → ι) (w : ι → ℂ)

/-- Evaluate the indicator-weighted sum at j. -/
theorem window_factor_delta (j : ι) :
    (∑ i, ((if j = i then (1 : ℕ) else 0 : ℕ) : ℂ) * w i) = w j := by
  calc
    (∑ i, ((if j = i then (1 : ℕ) else 0 : ℕ) : ℂ) * w i) =
        ∑ i, (if j = i then w i else (0 : ℂ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : j = i <;> simp [h]
    _ = w j := by
      simp

end BMSZ.Theory.LeviExtension.CompactBase
