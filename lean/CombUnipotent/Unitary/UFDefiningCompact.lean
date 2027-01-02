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

/-- A continuous positive height has a uniform power bound on a compact set. -/
theorem frequency_defining_compact [TopologicalSpace G] (H : G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hcont : Continuous H) (D : Set G) (hD : IsCompact D) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ D, H g ^ α ≤ C := by
  have hcont' : Continuous (fun g => H g ^ α) :=
    hcont.rpow_const (fun g =>
      Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (hH g))))
  have hcomp : IsCompact ((fun g => H g ^ α) '' D) := hD.image hcont'
  obtain ⟨c, hc⟩ := hcomp.bddAbove
  refine ⟨max 0 c, le_max_left 0 c, ?_⟩
  intro g hg
  exact le_trans (hc ⟨g, hg, rfl⟩) (le_max_right 0 c)

end BMSZ.Theory.Paper.JAMS
