import CombUnipotent.Theory.WavefrontFamilyModel
import CombUnipotent.Theory.WavefrontFamilyAppendix

/-! # The selected parabolic comparison at every parameter of the family -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {ι : Type}

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)} {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  (d : InducedFamily Z u ι)

variable (j : ι)
  (sv : (d.parabolic Z u ha).SchmidVilonen)
  (eq : WavefrontEquation (d.parabolic Z u ha))

include sv in
/-- Schmid--Vilonen on the family supplies the target identity on
the good filtration of each actual normalized induction. -/
theorem InducedFamily.witness :
    TargetWitness Z u (d.Y j).τ (d.n j) :=
  ⟨d.M j,d.good j,(d.at_index Z u ha j sv).2⟩

include eq in
/-- This uses only the wavefront part of the local theorem.
No support bound is extracted from it. -/
theorem InducedFamily.equation :
    WavefrontEquation (model Z u (d.pair Z u ha j)) :=
  fun _ h ↦ eq j h

variable [T2Space X] [ContinuousSMul ℂ X]
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (h : Setup s xs q)

include sv hv in
theorem InducedFamily.source_eq (t : ι) :
    d.m = source_classes u v :=
  (source_comparison_iff Z u ha hv (d.pair Z u ha t)).mp (d.at_index Z u ha t sv).1

include h sv eq hv in
theorem InducedFamily.inputs (hb : MatrixSupport Z u (d.Y j).τ) :
    TargetInputs Z u v (d.Y j).τ := by
  have b := source_bounded Z u (d.pair Z u ha j) ha
  obtain ⟨w,hw,hw'⟩ := expansion_of_equation (model Z u (d.pair Z u ha j))
    (ranges u h).1 (middle_dimension u h) (ranges u h).2 (d.equation Z u ha j eq) () b
  have e := d.source_eq Z u ha sv hv j
  exact ⟨hb,d.n j,w,e.symm.trans hw,d.witness Z u ha j sv,hw'⟩

variable {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

include h hv in
theorem InducedFamily.registered (reg : d.parabolic Z u ha ∈ D.parabolics)
    (hb : MatrixSupport Z u (d.Y j).τ) : TargetInputs Z u v (d.Y j).τ :=
  d.inputs Z u ha j (hSchmidVilonen.out _ reg)
    ((comparisons_iff _).mp (hWavefrontInduction.out _ reg)).2 hv h hb

end WavefrontRow
end BMSZ.Theory
