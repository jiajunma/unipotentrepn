import CombUnipotent.Theory.GoodIntegralFullStage
import CombUnipotent.Theory.WavefrontFamilyValue

/-! # The top dimensional formula after the quotient support bound -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace GoodIntegral.FullBound
open WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {ι : Type}

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)} {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  (d : InducedFamily Z u ι)

variable (c : ∀ j, Controlled (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) (d.Y j).τ)

include c in
theorem bounded_family : InductionBound (d.parabolic Z u ha) := by
  intro j _
  have : SeparatingDual ℂ (d.Y j).X := Moment.separating
  exact (c j).on_good _ _ (d.good j)

variable (sv : (d.parabolic Z u ha).SchmidVilonen)
    (eq : WavefrontEquation (d.parabolic Z u ha))

include c eq in
theorem barbasch : (d.parabolic Z u ha).Barbasch :=
  (comparisons_iff _).mpr ⟨bounded_family Z u ha d c,eq⟩

include c eq sv in
theorem comparison (j : ι) :
    (model Z u (d.pair Z u ha j)).SchmidVilonen ∧ (model Z u (d.pair Z u ha j)).Barbasch :=
  ⟨d.at_index Z u ha j sv,(d.barbasch Z u ha).mp (barbasch Z u ha d c eq) j⟩

/-- The actual pair giving both rank readings for one parameter. -/
def readings (h : Setup s xs q) (j : ι) :
    Weak.RealCycles Z u π (d.Y j).τ :=
  WavefrontRow.of_split Z u (d.pair Z u ha j) h ha (d.at_index Z u ha j sv)
    (fun _ b ↦ bounded_family Z u ha d c j b) (d.equation Z u ha j eq)

variable [T2Space X] [ContinuousSMul ℂ X]
    (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (h : Setup s xs q)

include c eq sv h hv in
theorem multiplicity (j : ι)
    (o) (ho : o ∈ (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))).points) :
    Weak.multiplicity (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) (d.M j).Gr o =
      InducedWeak s xs q v o := by
  have b := source_bounded Z u (d.pair Z u ha j) ha
  have e := (d.equation Z u ha j eq) () b _
    (((flag u).geometric_rule_iff (row_type (F := Z.family) (k := k))
      (ranges u h).1 (ranges u h).2).mpr rfl)
  change d.n j = (flag u).orbitMap s.dual (DualPart.momentDescent xs (q.1+q.2)) d.m at e
  rw [d.source_eq Z u ha sv hv j] at e
  have n : RealClasses.encode (d.n j) = InducedWeak s xs q v := by
    rw [e]
    exact output_eq Z u v h hv
  rw [← n]
  exact (target_coefficients Z u (d.pair Z u ha j) (d.at_index Z u ha j sv)
    (bounded_family Z u ha d c j b) o ho).symm

end GoodIntegral.FullBound
end BMSZ.Theory
