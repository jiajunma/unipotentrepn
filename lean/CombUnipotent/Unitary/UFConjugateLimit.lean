import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFConjugateError

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- Every fixed real combination has a vanishing residual. -/
theorem frequency_conjugate_limit (b : ι → ℝ) (ξ : ι → ℝ) (d : ℕ → ι → V) (v : ℕ → V) (he : ∀ i, Tendsto (fun n : ℕ => d n i - (Complex.I * ((ξ i) : ℂ)) • v n) atTop (𝓝 (0))) : Tendsto (fun n : ℕ => (∑ i, (b i : ℂ) • d n i) - (Complex.I * (((∑ i, b i * ξ i)) : ℂ)) • v n) atTop (𝓝 (0)) := by
  have h : Tendsto (fun n : ℕ => ∑ i, (b i : ℂ) •
      (d n i - (Complex.I * ((ξ i) : ℂ)) • v n)) atTop (𝓝 (0 : V)) := by
    simpa only [smul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.univ : Finset ι)
        (fun i _ => (he i).const_smul (b i : ℂ)))
  simpa only [frequency_conjugate_error] using h

end BMSZ.Theory.Paper.JAMS
