import CombUnipotent.Theory.MixedParameterLiftAction

/-! # Reading the final determinant bit on the original lift plan -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Lift
open Orbit.MYD _root_.ILS
variable {xs : DualPart} {s : Kind} {T : Tower} {C : Charts T} {M : LiftPlan}
  (g : GoodPacket M C) (h : OrbitInput xs (root s)) (z : Signs) (t : Labels xs s z)

/-- The actual input of the lift plan and its optional final twist. -/
structure Choice (xs : DualPart) (s : Kind) (z : Signs) where
  p : Paint xs
  kind : p.kind = s
  sign : p.sign = z
  bit : Fin 2
  valid : bit.val < twists xs p.kind

def select : Choice xs s z :=
  if e : quaternionic s then
    let q := starInput h e z t
    ⟨q.p,q.kind,q.sign,0,by unfold twists; split <;> decide⟩
  else
    let q := nodeEquiv h (Bool.eq_false_iff.mpr e) z t.1
    ⟨ordinaryPaint q.val,q.property.1,q.property.2,t.2.castLE (twists_le xs s),by
      change t.2.val < twists xs q.val.kind
      rw [q.property.1]
      exact t.2.isLt⟩

theorem prediction :
    ACResult.linearPre (select h z t).bit (select h z t).p.cycle =
      GoodPacket.prediction h z t := by
  unfold select GoodPacket.prediction
  split
  · rename_i e
    exact (starInput h e z t).prediction
  · exact ordinary_cycle _ _

abbrev original (M : LiftPlan) :=
  FinalTwist.byBit (M.rep (select h z t).p) (select h z t).bit

theorem presents : C.Presents (original h z t M) (g.lift h z t).val := by
  let E (q : Choice xs s z) (a : T.A) := C.Presents (FinalTwist.byBit (M.rep q.p) q.bit) a
  change E (select h z t) (g.lift h z t).val
  by_cases e : quaternionic s
  · let q := starInput h e z t
    rw [select,dite_eq_left e,GoodPacket.lift,dite_eq_left e]
    change C.Presents (FinalTwist.byBit (M.rep q.p) 0) _
    rw [FinalTwist.zero]
    exact g.star.models q.p (q.kind.symm ▸ e)
  · let q := nodeEquiv h (Bool.eq_false_iff.mpr e) z t.1
    rw [select,dite_eq_right e,GoodPacket.lift,dite_eq_right e]
    exact g.ordinary.presents q.val (t.2.castLE (twists_le xs s)) (by
      rw [q.property.1]
      exact t.2.isLt)

end Lift

end BMSZ.Theory.MixedParameter
