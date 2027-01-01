import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedTraceLimit
import CombUnipotent.LeviExtension.InducedTracePositive
import CombUnipotent.LeviExtension.InducedJTwoCongr
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Taking the absolute value preserves the trace limit. -/
theorem section_abs_det_jet (M : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (he : M 0 = 1) (hd : ∀ i j, HasDerivAt (fun s => M s i j) (A i j) 0) : sectionJet (fun t => ((|(M t).det| : ℝ) : ℂ)) 1 (A.trace : ℂ) := by
  refine sectionJet_congr (fun t => ((M t).det : ℂ)) 1 (A.trace : ℂ)
    (section_det_jet M A he hd) (fun t => ((|(M t).det| : ℝ) : ℂ)) ?_
  have hpos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (M t).det :=
    (section_det_positive M A he hd).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos] with t ht
  exact congrArg (fun r : ℝ => (r : ℂ)) (abs_of_pos ht).symm

end BMSZ.Theory.LeviExtension
