import CombUnipotent.Theory.WavefrontFamilyLocal
import CombUnipotent.Theory.WavefrontCanonical

/-! # The common real target cycle for all Levi extensions -/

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

variable {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
  [T2Space X] [ContinuousSMul ℂ X]
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (h : Setup s xs q) (reg : d.parabolic Z u ha ∈ D.parabolics)

include reg h hv in
/-- Constancy of the ambient cycle is a conclusion of the one
registered comparison, prior to any identification of the spaces. -/
theorem InducedFamily.value (j : ι) : d.n j = outputCycle Z u v := by
  obtain ⟨sv,t⟩ := ParabolicModel.comparisons reg
  have w := d.equation Z u ha j ((comparisons_iff _).mp t).2
  have g := w () (source_bounded Z u (d.pair Z u ha j) ha) _
    (((flag u).geometric_rule_iff (row_type (F := Z.family) (k := k))
      (ranges u h).1 (ranges u h).2).mpr rfl)
  change d.n j = (flag u).orbitMap s.dual (DualPart.momentDescent xs (q.1+q.2)) d.m at g
  rw [d.source_eq Z u ha sv hv j] at g
  exact g

include reg h hv in
theorem InducedFamily.encoded (j : ι) :
    RealClasses.encode (d.n j) = InducedWeak s xs q v := by
  rw [d.value Z u ha hv h reg j]
  exact output_eq Z u v h hv

include reg h hv in
theorem InducedFamily.multiplicity (j : ι) (hb : MatrixSupport Z u (d.Y j).τ)
    (o) (ho : o ∈ (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))).points) :
    Weak.multiplicity (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) (d.M j).Gr o =
      InducedWeak s xs q v o := by
  have : SeparatingDual ℂ (d.Y j).X := Moment.separating
  have b := bounded_of_matrix Z u h hb (d.good j)
  have sv := d.at_index Z u ha j (hSchmidVilonen.out _ reg)
  rw [← d.encoded Z u ha hv h reg j]
  exact (target_coefficients Z u (d.pair Z u ha j) sv b o ho).symm

end WavefrontRow
end BMSZ.Theory
