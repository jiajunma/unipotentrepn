import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The square root plus one never vanishes. -/
theorem section_sqrt_modulus_add_one_ne (D : Decomposition Q dk) (p : ℝ → Q) (t : ℝ) : (Real.sqrt (D.δ (p t)) : ℂ) + 1 ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at h'
  have hs := Real.sqrt_nonneg (D.δ (p t))
  linarith

end BMSZ.Theory.LeviExtension
