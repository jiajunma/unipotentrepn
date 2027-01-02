import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFConjugateDistance

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- A pointwise reverse triangle bound for a translated finite combination. -/
theorem frequency_conjugate_compare (b : ι → ℝ) (ξ : ι → ℝ) (L : V ≃ₗᵢ[ℂ] V) (d : ι → V) (v : V) (hv : ‖v‖ = 1) : ‖‖L (∑ i, (b i : ℂ) • d i)‖ - |(∑ i, b i * ξ i)|‖ ≤ ‖(∑ i, (b i : ℂ) • d i) - (Complex.I * (((∑ i, b i * ξ i)) : ℂ)) • v‖ := by
  rw [L.norm_map]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
    (frequency_conjugate_distance v (∑ i, (b i : ℂ) • d i) (∑ i, b i * ξ i) hv)

end BMSZ.Theory.Paper.JAMS
