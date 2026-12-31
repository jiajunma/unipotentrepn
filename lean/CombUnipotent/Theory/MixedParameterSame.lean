import CombUnipotent.Theory.MixedParameterBundle

/-! # The verified type A scope leaves every good-parity label unchanged -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Verified

variable {T : Tower} {C : Charts T} {L L' : LiftPlan}

theorem representation (a : TowerPlan L C) (b : TowerPlan L' C)
    (hc : a.chars = b.chars) (ho : a.origin = b.origin) {xs : DualPart} (p : Paint xs) :
    a.rep p = b.rep p := by
  induction xs with
  | nil => rw [TowerPlan.rep,TowerPlan.rep,ho]
  | cons _ _ ih => rw [a.step,b.step,hc,ih p.tail]

theorem lift {E E' : LocalData} [Fact (LocalData.CharacterActionOn E)] [Fact (LocalData.PrimitiveOn E)] [Fact (LocalData.CharacterActionOn E')] [Fact (LocalData.PrimitiveOn E')]
    (a : ConstructionModel E C) (b : ConstructionModel E' C)
    (hc : a.comparison.chars = b.comparison.chars) (ho : a.comparison.origin = b.comparison.origin)
    (i : Parameter) (x : Labels i.xs i.s i.z) :
    (a.lift i.orbit i.z x).val = (b.lift i.orbit i.z x).val := by
  unfold ConstructionModel.lift GoodPacket.lift
  split
  · rename_i h
    exact representation _ _ hc ho (starInput i.orbit h i.z x).p
  · rename_i h
    let p := (nodeEquiv i.orbit (Bool.eq_false_iff.mpr h) i.z x.1).val
    let e := x.2.castLE (twists_le i.xs i.s)
    change (a.comparison.chars.det p.kind p.sign e).perm (a.comparison.rep (ordinaryPaint p)) =
      (b.comparison.chars.det p.kind p.sign e).perm (b.comparison.rep (ordinaryPaint p))
    rw [hc,representation _ _ hc ho]

theorem same_label {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] {M : Models} {b : Catalog D M}
    {r : M.Registered} (v : b.Realized r) (i : Parameter) (x : Labels i.xs i.s i.z) :
    (realized v).label i x = v.label i x := by
  rw [← same_lift,← same_lift v]
  refine lift (E := (catalog b).scopeData r) (E' := b.scopeData r)
    (C := b.charts r) (originalModel (realized v)) (originalModel v) ?_ ?_ i x
  · rfl
  · rfl

end Verified

end BMSZ.Theory.MixedParameter
