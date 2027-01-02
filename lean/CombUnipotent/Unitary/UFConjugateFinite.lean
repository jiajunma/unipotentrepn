import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFConjugateMax

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- At least one limiting coordinate reaches one for a test with vanishing error. -/
theorem frequency_conjugate_finite (d : ℕ → ι → ℝ) (f : ℕ → ℝ) (a : ι → ℝ) (hd : ∀ n i, 0 ≤ d n i) (hf : Tendsto (fun n : ℕ => f n) atTop (𝓝 (0))) (ha : ∀ i, Tendsto (fun n : ℕ => d n i) atTop (𝓝 (a i))) (htest : ∀ n (r : ℝ), 0 ≤ r → (∀ j, d n j ≤ r) → 1 ≤ f n + r) : ∃ j, 1 ≤ a j := by
  by_contra h
  push_neg at h
  have hf1 : ∀ᶠ n in atTop, f n < 1 :=
    hf.eventually (Iio_mem_nhds zero_lt_one)
  have hsum : ∀ j, ∀ᶠ n in atTop, f n + d n j < 1 := by
    intro j
    have hlim : Tendsto (fun n => f n + d n j) atTop (𝓝 (a j)) := by
      simpa only [zero_add] using hf.add (ha j)
    exact hlim.eventually (Iio_mem_nhds (h j))
  have hall : ∀ᶠ n in atTop, ∀ j, f n + d n j < 1 :=
    Filter.eventually_all.mpr hsum
  obtain ⟨n, hfn, hdn⟩ := (hf1.and hall).exists
  rcases frequency_conjugate_max (d n) (f n) (hd n) (htest n) with hc | ⟨j, hj⟩
  · exact (not_le_of_gt hfn) hc
  · exact (not_le_of_gt (hdn j)) hj

end BMSZ.Theory.Paper.JAMS
