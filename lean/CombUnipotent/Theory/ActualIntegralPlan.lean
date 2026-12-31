import CombUnipotent.Theory.ActualIntegralChart
import CombUnipotent.Theory.GoodTowerSelection

/-! # Keeping both integral readings for the actual next lift of a registered plan -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

namespace RegisteredPlan

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] (m : RegisteredPlan D L) (p : Paint (x :: xs))

/-- This uses the specific step chosen by LiftPlan.next. A registered
plan provides the actual input character of its selected entry. -/
theorem actual (hd : 2 ≤ (L.obj p).sig.dim) :
    let X := m.plan.rep p.tail
    let P := p.program (L.labels p) (L.labels p.tail) hd
    ∃ (w : Witness X) (U R : ClassicalGroup)
        (F : (L.obj p.tail).Family U R (L.obj p).sig.kind P.orbit (L.obj p.tail).signs),
      (m.plan.next p).Selected P F ∧ F.Outputs X.π w.pair (L.obj p.tail).order (L.obj p.tail).cycle ∧
      Result (m.plan.next p).rep ∧
      ∀ v : Witness X, Nonempty ((m.plan.next p).Integral v) ∧
        ∀ J : (m.plan.next p).Integral v, (m.plan.next p).Identifies J := by
  have prev := m.plan.series p.tail
  obtain ⟨_,hp,r⟩ := prev.verified.1.induction
  have row := GoodTower.selected m p
  obtain ⟨hA,hS,⟨th⟩,_⟩ :=
    (row.data (m.stages p) (m.stages p.tail) prev
      (Paper.Howe.cycle_assignment m (m.plan.history p.tail))).large hd
  have c := row.characters.actions (L.labels p) (L.labels p.tail) hd hA hS
  exact (m.plan.next p).actual_real_forms _ th c (row.large hd).2.1 hp r
    (prev.verified.1.unique r)

end RegisteredPlan

end BMSZ.Theory
