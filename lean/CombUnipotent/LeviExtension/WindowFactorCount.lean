import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Split the range sum using the successor-range identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ℕ → ι) (w : ι → ℂ)

/-- Split the range sum using the successor-range identity. -/
theorem window_factor_count (n : ℕ) (i : ι) :
    (∑ k ∈ Finset.range (n+1), if σ k = i then (1:ℕ) else 0) =
      (∑ k ∈ Finset.range n, if σ k = i then (1:ℕ) else 0) + (if σ n = i then 1 else 0) := by
  simpa using (Finset.sum_range_succ (fun k => if σ k = i then (1 : ℕ) else 0) n)

end BMSZ.Theory.LeviExtension.CompactBase
