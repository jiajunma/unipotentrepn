import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

/-- Multiplying by a nonzero parameter recovers the increment. -/
theorem sectionSlope_increment (f : ℝ → V) (v : V) (t : ℝ) (ht : t ≠ 0) : (t : ℂ) • sectionSlope f v t = f t - v := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [sectionSlope, smul_smul, mul_inv_cancel₀ ht', one_smul]

end BMSZ.Theory.LeviExtension
