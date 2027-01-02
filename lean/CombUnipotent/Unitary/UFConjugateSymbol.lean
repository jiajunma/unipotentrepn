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

/-- Pull the complex unit and the common vector through the real linear combination. -/
theorem frequency_conjugate_symbol (b : ι → ℝ) (ξ : ι → ℝ) (v : V) :
    (Complex.I * (((∑ i, b i * ξ i)) : ℂ)) • v =
      ∑ i, (b i : ℂ) • ((Complex.I * ((ξ i) : ℂ)) • v) := by
  push_cast
  simp only [Finset.mul_sum, Finset.sum_smul, smul_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun z : ℂ => z • v)
  ring

end BMSZ.Theory.Paper.JAMS
