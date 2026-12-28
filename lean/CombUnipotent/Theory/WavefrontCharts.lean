import CombUnipotent.Theory.WavefrontGeometry
import CombUnipotent.Theory.WavefrontReadPoint

/-! # The full weak assignment on the normalized induced action -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open InductionStep.ClassicalGroup

variable {A : Stage} {U R : InductionStep.ClassicalGroup} {s : Kind}
  {xs : DualPart} {q : Signs} {i : Cases s xs}
  (Z : Weak.Diagrams A.toClassicalGroup U R s xs q i) {X : Smooth A}
  {L : Sections R} {Y : Sections U} (h : Setup s xs q)
  (hv : A.cycle ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (a : A.toClassicalGroup.CoverData)
  (ha : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)

include h hv ha

set_option maxHeartbeats 1500000 in
theorem weak_row (e : Z.family.RowSections X L Y) :
    Z.family.W.has Y.τ (InducedWeak s xs q A.cycle) := by
  cases e with
  | chart k u ψ hψ R R' hpr L₁ L₂ hpow hdeck hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂
      hL hR hd hd' hT₁ hT₂ hσ hπ hτ hτ' wave =>
    exact from_actual u h hv ha wave

/-- This works independently on each factor, before the principal
series for different characters are summed together. -/
theorem weak_chart (r : Result X) (hg : GoodGrowth.Moderate X)
    (e : Family.ParabolicSections Z X L Y) :
    (Weak.actual (Z.phase i).target (doubledOrbit s xs (q.1+q.2))).has Y.τ
      (InducedWeak s xs q A.cycle) :=
  weak_row Z h hv a ha (e.row Z h hv a ha r hg)

end WavefrontRow
end BMSZ.Theory
