import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- Split the difference quotient of an applied operator. -/
theorem sectionSlope_operator (A : ℝ → V →ₗ[ℂ] V) (f : ℝ → V) (v : V) (t : ℝ) : sectionSlope (fun r => A r (f r)) v t = A t (sectionSlope f v t) + sectionSlope (fun r => A r v) v t := by
  simp only [sectionSlope, map_smul, map_sub]
  rw [← smul_add]
  congr 1
  abel

end BMSZ.Theory.LeviExtension
