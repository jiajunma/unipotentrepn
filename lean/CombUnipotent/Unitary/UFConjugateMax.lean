import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- The upper bound test forces a large entry or a large error term. -/
theorem frequency_conjugate_max (d : ι → ℝ) (c : ℝ) (hd : ∀ i, 0 ≤ d i) (htest : ∀ (r : ℝ), 0 ≤ r → (∀ j, d j ≤ r) → 1 ≤ c + r) : 1 ≤ c ∨ ∃ j, 1 ≤ c + d j := by
  classical
  by_cases hι : Nonempty ι
  · letI := hι
    obtain ⟨j, hj, hmax⟩ := Finset.univ.exists_max_image d Finset.univ_nonempty
    right
    exact ⟨j, htest (d j) (hd j) (fun i => hmax i (Finset.mem_univ i))⟩
  · left
    have h := htest 0 le_rfl (fun j => (hι ⟨j⟩).elim)
    simpa using h

end BMSZ.Theory.Paper.JAMS
