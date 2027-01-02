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
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFDyadicModel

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

/-- A polynomial projection estimate transfers back with unchanged radius exponent. -/
theorem frequency_defining_transport (C₀ : Subgroup G) [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hr : ∀ g k : G, k ∈ C₀ → H (g*k) = H g) (J : W →ₗᵢ[ℂ] V) (L : W → ℝ) (h : polynomialTest (fun x => compactTestNorm U P (subgroupTestHeight C₀ H) α (J x)) L) : polynomialTest (fun x => compactTestNorm U P H α (J x)) L := by
  rcases h with ⟨a, ha_pos, B, hb⟩
  refine ⟨a * (H 1) ^ α, ?_, B, ?_⟩
  · exact mul_pos ha_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hH 1)) α)
  · intro R hR x hx
    have hR0 : 0 ≤ R := le_trans zero_le_one hR
    have hbound : ‖J x‖ ≤ a * R ^ B * compactTestNorm U P (subgroupTestHeight C₀ H) α (J x) := by
      rw [J.norm_map]
      exact hb R hR x hx
    have h' := compactTestNorm_transfer C₀ U P H α hH ha hc hr (J x) a R B
      (le_of_lt ha_pos) hR0 hbound
    rw [J.norm_map] at h'
    exact h'

end BMSZ.Theory.Paper.JAMS
