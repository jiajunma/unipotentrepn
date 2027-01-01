import CombUnipotent.LeviExtension.InducedPolarCover
import CombUnipotent.LeviExtension.InducedPolarRightHaar
import CombUnipotent.LeviExtension.InducedPolarInvHaar
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The original Haar measure is two-sided and invariant under inversion. -/
theorem polar_matrix_haar_invariance [T2Space G] [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃ₜ* G) (K : Subgroup G) [CompactSpace K] (L : Subgroup G) [CompactSpace L] (R : G →* Matrix ι ι ℂ) (hθ : ∀ x : G, R (θ x) * (R x)ᴴ = 1) (hL : ∀ x : G, R x = 1 → x ∈ L) (hp : ∀ x : G, ∃ s : G, ∃ k : K, x = s * (k : G) ∧ (R s)ᴴ = R s) : μ.IsMulRightInvariant ∧ μ.IsInvInvariant := by
  have h : ∀ x : G, modularCharacter x = 1 :=
    polar_matrix_character μ θ K L R hθ hL hp
  exact ⟨polar_right_invariant μ h, polar_inv_invariant μ h⟩

end BMSZ.Theory.LeviExtension
