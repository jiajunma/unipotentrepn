import CombUnipotent.LeviExtension.InducedModNe
import CombUnipotent.LeviExtension.InducedModSquare
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Rationalizing the square-root difference quotient. -/
theorem section_sqrt_modulus_slope (D : Decomposition Q dk) (p : ℝ → Q) (t : ℝ) : sectionSlope (fun t => (Real.sqrt (D.δ (p t)) : ℂ)) 1 t = sectionSlope (fun t => (D.δ (p t) : ℂ)) 1 t / ((Real.sqrt (D.δ (p t)) : ℂ) + 1) := by
  rw [eq_div_iff (section_sqrt_modulus_add_one_ne D p t)]
  simp only [sectionSlope, smul_eq_mul]
  rw [← section_sqrt_modulus_squared D p t]
  ring

end BMSZ.Theory.LeviExtension
