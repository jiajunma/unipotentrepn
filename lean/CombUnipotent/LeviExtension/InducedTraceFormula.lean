import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedTraceMod
import CombUnipotent.LeviExtension.InducedModFormula
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Factored section differentiation with the positive half trace. -/
theorem invertedValue_half_trace (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) (u w : X.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k * (c t)⁻¹) y) (invertedValue S k y) u) (M : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (he : M 0 = 1) (hd : ∀ i j, HasDerivAt (fun s => M s i j) (A i j) 0) (hD : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D.δ (p t) = |(M t).det|) (hw : sectionJet (fun t => X.act (S.levi (p t)) (invertedValue S k y)) (invertedValue S k y) w) (hc : ContinuousAt (fun z : ℝ × X.V => normalizedOperator S (p z.1) z.2) (0, u)) : invertedValue S k z = u + (w + ((A.trace : ℂ) / 2) • invertedValue S k y) := by
  refine invertedValue_half_modulus S k y g p c ?_ z hy u w m h0 hu (A.trace : ℂ) ?_ hw hc
  · assumption
  · exact section_trace_jet D p M A he hd hD

end BMSZ.Theory.LeviExtension
