import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option
import CombUnipotent.Unitary.UFCompactPathVelocity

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

/-- The compact displacement is bounded by the path length estimate. -/
theorem frequency_path_endpoint (U : G →* (V ≃ₗᵢ[ℂ] V)) (J : W →ₗᵢ[ℂ] V) (D : ι → W →ₗ[ℂ] W) (z : ι → ℝ) (x : W) (q : ℝ → G) (hq : q 0 = 1) (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => U (q s) (J x)) (U (q t) (J (∑ j, z j • D j x))) t) : ‖U (q 1) (J x) - J x‖ ≤ (∑ j, |z j|) * ‖fun j => D j x‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => U (q t) (J x))
    (f' := fun t => U (q t) (J (∑ j, z j • D j x)))
    (C := (∑ j, |z j|) * ‖fun j => D j x‖)
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => by
      rw [(U (q t)).norm_map, J.norm_map]
      exact frequency_path_velocity D z x)
  simpa [hq] using h

end BMSZ.Theory.Paper.JAMS
