import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import CombUnipotent.Unitary.UFHSModel
import CombUnipotent.Unitary.UFHSContinuous
import CombUnipotent.Unitary.UFHSRight
import CombUnipotent.Unitary.UFHSInverse
import CombUnipotent.Unitary.UFHSLower
import CombUnipotent.Unitary.UFHSMul
import CombUnipotent.Unitary.UFHSValue
import CombUnipotent.Unitary.UFHeightOn
import CombUnipotent.Unitary.UFHeightOne
import CombUnipotent.Unitary.UFHeightProduct
import CombUnipotent.Unitary.UFHeightSandwich
import CombUnipotent.Unitary.UFHeightTransfer
import CombUnipotent.Unitary.UFDefiningCompact

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open Set BMSZ.Analysis.SectionTen.HarishChandra
variable {G K₀ E I : Type} [Group G] [Group K₀] [TopologicalSpace K₀]
  [IsTopologicalGroup K₀] [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω]

/-- All supported endpoints in one compact set have a common weight bound. -/
theorem frequency_defining_endpoints [TopologicalSpace G] [IsTopologicalGroup G] (M₀ : G →* Matrix I I ℂ) (hcont : Continuous M₀) (α : ℝ) (ha : 0 ≤ α) (f : Option ι → Ω → ℂ) (q : ℕ → Ω → ℝ → G) (N : ℕ) (D : Set G) (hD : IsCompact D) (he : ∀ j n, N ≤ n → ∀ t, f j t ≠ 0 → q n t 1 ∈ D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j n, N ≤ n → ∀ t, f j t ≠ 0 → definingMatrixHeight M₀ (q n t 1) ^ α ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    frequency_defining_compact (definingMatrixHeight M₀) α
      (fun g => definingMatrixHeight_one_le M₀ g) ha
      (definingMatrixHeight_continuous M₀ hcont) D hD
  refine ⟨C, hC, ?_⟩
  intro j n hn t hf
  exact hbound _ (he j n hn t hf)

end BMSZ.Theory.Paper.JAMS
