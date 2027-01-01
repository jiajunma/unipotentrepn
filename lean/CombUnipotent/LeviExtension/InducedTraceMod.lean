import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedTraceAbs
import CombUnipotent.LeviExtension.InducedJTwoCongr
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The actual modulus curve has the trace as its derivative. -/
theorem section_trace_jet (D : Decomposition Q dk) (p : ℝ → Q) (M : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (he : M 0 = 1) (hd : ∀ i j, HasDerivAt (fun s => M s i j) (A i j) 0) (hD : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D.δ (p t) = |(M t).det|) : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 (A.trace : ℂ) := by
  refine sectionJet_congr (fun t => ((|(M t).det| : ℝ) : ℂ)) 1 (A.trace : ℂ)
    (section_abs_det_jet M A he hd) (fun t => (D.δ (p t) : ℂ)) ?_
  filter_upwards [hD] with t ht
  exact congrArg (fun r : ℝ => (r : ℂ)) ht.symm

end BMSZ.Theory.LeviExtension
