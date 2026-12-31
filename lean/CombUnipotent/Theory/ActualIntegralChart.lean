import CombUnipotent.Theory.ActualIntegralSummand
import CombUnipotent.Theory.GoodParabolicSeries

/-! # From the parabolic chart to the actual weighted averages -/

noncomputable section

namespace BMSZ.Theory.GoodParabolic
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

attribute [local instance] GoodCharacter.expanded_character

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

namespace Chart

variable {domain : LiftDomain} (m : Chart D W b c p hd domain)
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))
  (z : (L.obj p).toClassicalGroup.CoverData)
  (ez : (L.obj p).cycles = lines z (SquareRoot.orbit p))

/-- Use the differential action on the given oscillator of the chart. -/
def selectedLift (X : Smooth (L.obj p.tail)) : Theta (L.obj p) X x :=
  theta (L.labels p) (L.labels p.tail) hd m.Z.family m.same m.Z.tests
    (d.last c (L.labels p) (b.out p)) X m.action

theorem selected_registered (X : Smooth (L.obj p.tail)) (r : Series p.tail X) :
    RegisteredRow (W.bind C D) (m.selectedLift X) := by
  have reg : RegisteredRow D (m.selectedLift X) :=
    ⟨frame (L.labels p) (L.labels p.tail) hd m.Z.family m.same m.Z.tests
      (d.last c (L.labels p) (b.out p)) X m.action m.tests,m.scope X r,m.registered⟩
  exact Tensors.bound_iff.mpr ⟨reg,Tensors.assigned _ _ m.oscillator⟩

include e hv hc ez in
/-- The witness given by the comparison on the open chart also works
for the actual two integrals in every signature and determinant test. -/
theorem integrals [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] (X : Smooth (L.obj p.tail))
    (r : W.Admits C L domain p.tail X) :
    IntegralStep (L.labels p) (L.labels p.tail) hd m.Z.family (m.selectedLift X) := by
  obtain ⟨w,hw⟩ := m.data a e hv hc X r
  let f := m.action.differential _ (incoming (L.labels p) (L.labels p.tail) hd m.Z.family) X
  let last := d.last c (L.labels p) (b.out p)
  have h₁ := make_characters (L.labels p) (L.labels p.tail) hd m.Z.family last X m.Z.tests m.same f
  have h₂ := make_selected (L.labels p) (L.labels p.tail) hd m.Z.family last X m.Z.tests m.same f
    m.Z.readings z ez
  exact actual_row (D := W.bind C (GoodCharacter.expanded D)) (L.labels p) (L.labels p.tail) hd m.Z.family
    a e z ez (Or.inr ⟨z,_,ez⟩) (Or.inr ⟨a,_,e⟩) (m.selected_registered X r.series)
    h₁ h₂ m.Z.tests m.Z.readings r.series hw

end Chart

end BMSZ.Theory.GoodParabolic
