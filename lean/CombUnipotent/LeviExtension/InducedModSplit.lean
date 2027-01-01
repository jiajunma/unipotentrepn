import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

/-- Split the difference quotient of a scalar times a vector. -/
theorem sectionSlope_weighted (b : ℝ → ℂ) (f : ℝ → V) (v : V) (t : ℝ) : sectionSlope (fun r => b r • f r) v t = b t • sectionSlope f v t + sectionSlope b 1 t • v := by
  simp only [sectionSlope, smul_eq_mul]
  generalize (t : ℂ)⁻¹ = c
  module

end BMSZ.Theory.LeviExtension
