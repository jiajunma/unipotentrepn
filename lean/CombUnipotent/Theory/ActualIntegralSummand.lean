import CombUnipotent.Theory.ActualIntegralRow

/-! # A registered doubled summand and its actual integral realizations -/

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

namespace Summand

variable {p : Paint (x :: xs)} {s : p.Realizes S} {u : p.tail.Realizes A}
  {hd : 2 ≤ S.sig.dim} (m : Summand D s u hd X)

def lift : Theta S X x := make s u hd m.F X m.same m.d m.tests m.last

/-- At the prescribed large row the strict exponent is already known.
Both bounds and the selected full lift filtration are consequences. -/
theorem integrals [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)]
    (a : A.toClassicalGroup.CoverData) (ea : A.cycles = lines a (SquareRoot.orbit p.tail))
    (b : S.toClassicalGroup.CoverData) (eb : S.cycles = lines b (SquareRoot.orbit p))
    (hs : background S ∈ D.cycleStages) (ha : background A ∈ D.cycleStages)
    (prev : Series p.tail X) :
    IntegralStep s u hd m.F m.lift := by
  obtain ⟨_,hp,_⟩ := prev.verified.1.induction
  obtain ⟨w,hw⟩ := m.principal (FamilyBounds.margins s u hd m.F hp).2
  exact actual_row s u hd m.F a ea b eb hs ha m.scope
    (make_characters s u hd m.F m.last X m.tests m.same m.d)
    (make_selected s u hd m.F m.last X m.tests m.same m.d m.readings b eb)
    m.tests m.readings prev hw

end Summand

theorem SummandPlan.integrals [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] {domain : LiftDomain}
    (m : SummandPlan D L domain)
    (p : Paint (x :: xs)) (hd : 2 ≤ (L.obj p).sig.dim) (X : Smooth (L.obj p.tail))
    (prev : domain.Registered D L p.tail X) :
    ∃ q : Summand D (L.labels p) (L.labels p.tail) hd X,
      IntegralStep (L.labels p) (L.labels p.tail) hd q.F q.lift := by
  obtain ⟨q⟩ := m.large p hd X prev
  exact ⟨q,q.integrals (m.covers p.tail) (m.cycles p.tail) (m.covers p) (m.cycles p)
    (m.stages p) (m.stages p.tail) prev.series⟩

end BMSZ.Theory
