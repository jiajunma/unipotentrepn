import CombUnipotent.Theory.ScopedGood

/-! # Recovering the input row of the chosen full lift -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {L : Stages}
  {xs : DualPart} {x : ℕ} (r : RegisteredPlan D L) (p : Paint (x :: xs))

theorem selected :
    ModelRow D (L.labels p) (L.labels p.tail) (r.plan.next p) :=
  (r.step p (r.plan.rep p.tail) (r.plan.history p.tail)).choose_spec

theorem registered (hd : 2 ≤ (L.obj p).sig.dim) :
    RegisteredRow D (r.plan.next p) :=
  ((selected r p).large hd).1

end BMSZ.Theory.GoodTower
