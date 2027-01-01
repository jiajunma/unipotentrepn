import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The positive square root squares to the embedded modulus. -/
theorem section_sqrt_modulus_squared (D : Decomposition Q dk) (p : ℝ → Q) (t : ℝ) : (Real.sqrt (D.δ (p t)) : ℂ)^2 = (D.δ (p t) : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (D.positive (p t)).le]

end BMSZ.Theory.LeviExtension
