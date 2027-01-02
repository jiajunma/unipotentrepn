import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFCompactPathHeight
import CombUnipotent.Unitary.UFCompactPathLocal
import CombUnipotent.Unitary.UFCommonApprox
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel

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

/-- Small paths and the full compact multiplicity condition supply the fixed radius input. -/
theorem frequency_path_approx [CompleteSpace V] (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (α : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ α) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (J : W →ₗᵢ[ℂ] V) (D : ι → W →ₗ[ℂ] W) [CompactSpace K₀] (ιK : K₀ →* G) (hk : ∀ k, H (ιK k) = 1) (ρ : K₀ →* Module.End ℂ V) (hρ : ∀ k w, ρ k w = U (ιK k) w) (hr : FiniteTypes ρ) [Nonempty I] (B : K₀ →* (E ≃ₗᵢ[ℂ] E)) (d : OrthonormalBasis I ℂ E) (hB₀ : Function.Injective B) (hct : ∀ i, Continuous (fun k : K₀ => B k (d i))) (B₀ : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ → G) (hf : ∀ z ∈ B₀, F z 0 = 1) (hd : ∀ z ∈ B₀, ∀ x : W, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => U (F z s) (J x)) (U (F z t) (J (∑ j, z j • D j x))) t) (hcov : ∀ ε : ℝ, 0 < ε → ∃ O : Set K₀, IsOpen O ∧ 1 ∈ O ∧ ∀ k ∈ O, ∃ z ∈ B₀, (∑ j, |z j|) ≤ ε ∧ F z 1 = ιK k) : ∀ R : ℝ, 1 ≤ R → compactApproxAt (⟨J.toLinearMap.restrictScalars ℝ, J.norm_map⟩ : W →ₗᵢ[ℝ] V) (compactTestNorm U P H α) (fun x => ‖fun i => D i x‖) R := by
  exact column_common_approximation U P H α hH ha hc ιK
    (frequency_path_height H hm ιK hk) ρ hρ hr B d hB₀ hct
    (⟨J.toLinearMap.restrictScalars ℝ, J.norm_map⟩ : W →ₗᵢ[ℝ] V)
    (fun x => ‖fun i => D i x‖)
    (frequency_path_local U ιK J D B₀ F hf hd hcov)

end BMSZ.Theory.Paper.JAMS
