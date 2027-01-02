import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFCompactPathQuarter
import CombUnipotent.Unitary.UFCompactPathEndpoint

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

/-- One neighbourhood controls every vector at the prescribed derivative radius. -/
theorem frequency_path_local (U : G →* (V ≃ₗᵢ[ℂ] V)) (ιK : K₀ →* G) (J : W →ₗᵢ[ℂ] V) (D : ι → W →ₗ[ℂ] W) (B₀ : Set (ι → ℝ)) (F : (ι → ℝ) → ℝ → G) (hf : ∀ z ∈ B₀, F z 0 = 1) (hd : ∀ z ∈ B₀, ∀ x : W, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => U (F z s) (J x)) (U (F z t) (J (∑ j, z j • D j x))) t) (hcov : ∀ ε : ℝ, 0 < ε → ∃ O : Set K₀, IsOpen O ∧ 1 ∈ O ∧ ∀ k ∈ O, ∃ z ∈ B₀, (∑ j, |z j|) ≤ ε ∧ F z 1 = ιK k) : ∀ R : ℝ, 1 ≤ R → ∃ O : Set K₀, IsOpen O ∧ 1 ∈ O ∧ ∀ x : W, ‖fun j => D j x‖ ≤ R * ‖x‖ → ∀ k ∈ O, ‖U (ιK k) (J x) - J x‖ ≤ ‖x‖ / 4 := by
  intro R hR
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨O, ho, h1, hw⟩ := hcov (1 / (4 * R)) (by positivity)
  refine ⟨O, ho, h1, ?_⟩
  intro x hx k hk
  obtain ⟨z, hz, hs, he⟩ := hw k hk
  rw [← he]
  exact (frequency_path_endpoint U J D z x (F z) (hf z hz) (hd z hz x)).trans
    (frequency_path_quarter R _ _ _ hR
      (Finset.sum_nonneg (fun j _ => abs_nonneg (z j))) (norm_nonneg _) hs hx)

end BMSZ.Theory.Paper.JAMS
