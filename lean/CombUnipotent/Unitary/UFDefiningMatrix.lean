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
import CombUnipotent.Unitary.UFDefiningImage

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

/-- A compact matrix frame supplies right invariance on the full compact image. -/
theorem frequency_defining_matrix (M₀ : G →* Matrix I I ℂ) (ιK : K₀ →* G) (hK : ∀ k, M₀ (ιK k) * star (M₀ (ιK k)) = 1) : ∀ g k : G, k ∈ ιK.range → definingMatrixHeight M₀ (g*k) = definingMatrixHeight M₀ g := by
  apply frequency_defining_image (definingMatrixHeight M₀) ιK
  intro g k
  exact definingMatrixHeight_right M₀ ιK (fun j => by exact hK j) g k

end BMSZ.Theory.Paper.JAMS
