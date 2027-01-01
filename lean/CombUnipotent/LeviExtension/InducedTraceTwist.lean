import CombUnipotent.Analysis.CompactVacuumJacobi
import Mathlib.Analysis.Complex.RealDeriv
import CombUnipotent.LeviExtension.InducedTraceFormula
import CombUnipotent.LeviExtension.InducedModWeight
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

/-- The additional infinitesimal scalar twist and the half trace have the same sign. -/
theorem invertedValue_twist_trace (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) (u w : X.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k * (c t)⁻¹) y) (invertedValue S k y) u) (M : ℝ → Matrix ι ι ℝ) (A : Matrix ι ι ℝ) (he : M 0 = 1) (hd : ∀ i j, HasDerivAt (fun s => M s i j) (A i j) 0) (hD : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D.δ (p t) = |(M t).det|) (b : ℝ → ℂ) (a : ℂ) (hb : sectionJet b 1 a) (F : ℝ → X.V) (hw : sectionJet F (invertedValue S k y) w) (ht : ∀ᶠ t in 𝓝[≠] (0 : ℝ), b t • F t = X.act (S.levi (p t)) (invertedValue S k y)) (hc : ContinuousAt (fun z : ℝ × X.V => normalizedOperator S (p z.1) z.2) (0, u)) : invertedValue S k z = u + (w + a • invertedValue S k y + ((A.trace : ℂ) / 2) • invertedValue S k y) := by
  have hw' : sectionJet (fun t => X.act (S.levi (p t)) (invertedValue S k y))
      (invertedValue S k y) (w + a • invertedValue S k y) := by
    exact sectionJet_congr (fun r => b r • F r) (invertedValue S k y)
      (w + a • invertedValue S k y)
      (sectionJet_weighted b a hb F (invertedValue S k y) w hw)
      (fun t => X.act (S.levi (p t)) (invertedValue S k y)) ht
  exact invertedValue_half_trace S k y g p c (by assumption) z hy u
    (w + a • invertedValue S k y) m h0 hu M A (by assumption) hd hD hw' hc

end BMSZ.Theory.LeviExtension
