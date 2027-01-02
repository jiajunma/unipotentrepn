import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CombUnipotent.Unitary.UFConjugateSymbol

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {G V ι : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι]

/-- The residual of a real linear combination is the combination of the residuals. -/
theorem frequency_conjugate_error (b : ι → ℝ) (ξ : ι → ℝ) (d : ι → V) (v : V) :
    (∑ i, (b i : ℂ) • d i) - (Complex.I * (((∑ i, b i * ξ i)) : ℂ)) • v = ∑ i, (b i : ℂ) • (d i - (Complex.I * ((ξ i) : ℂ)) • v) := by
  rw [frequency_conjugate_symbol b ξ v, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact (smul_sub (b i : ℂ) (d i) _).symm

end BMSZ.Theory.Paper.JAMS
