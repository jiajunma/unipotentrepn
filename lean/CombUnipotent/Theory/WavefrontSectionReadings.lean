import CombUnipotent.Theory.WavefrontChanges
import CombUnipotent.Theory.WavefrontCharts

/-! # Arbitrary good filtrations on an individual induction chart -/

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

/-- On the target only the image of the marked class under the rank
map is prescribed. It is the same for all smooth realizations. -/
theorem chart_readings (r : Result X) (hg : GoodGrowth.Moderate X)
    (e : Family.ParabolicSections Z X L Y) :
    let d := (Z.phase i).target
    let ys := doubledOrbit s xs (q.1+q.2)
    let v := InducedWeak s xs q A.cycle
    (∃ w, (assignment d ys).has Y.τ w ∧ MYD.forget w = v) ∧ ReadsAll d ys Y.τ v := by
  have ht := weak_chart Z h hv a ha r hg e
  exact ⟨marked _ _ ht,reads_all (Z.phase i).target ht⟩

omit h hv in
theorem source_readings :
    ReadsAll a (DualPart.momentDescent xs (q.1+q.2)) X.π (MYD.forget A.cycle) :=
  reads_all a (Weak.forgets a _ ha)

end WavefrontRow
end BMSZ.Theory
