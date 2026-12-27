import CombUnipotent.Theory.MixedParameterLiftChoice

/-! # The marked cycle and representative of the exact residual lift -/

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

include g in
theorem place : Position C (M.obj (select h z t).p) s z :=
  ⟨(presents g h z t).choose,((M.labels _).kind.trans (select h z t).kind),
    ((M.labels _).sign.trans (select h z t).sign)⟩

include g in
theorem cycle :
    (M.obj (select h z t).p).cycles.has (original h z t M).π (GoodPacket.prediction h z t) := by
  rw [← prediction]
  exact M.cycle _ _ (select h z t).valid (g.ordinary.characters (place g h z t).valid)

theorem output (M : LiftPlan) :
    FinalTwist.Special (original h z t M) ∧ FinalTwist.Unitary (original h z t M) :=
  M.output (select h z t).p (select h z t).bit

def rep : Action (T.G s z) := action (place g h z t) (original h z t M)

def compare : Action.Match (rep g h z t) (T.rep s z (g.lift h z t).val) :=
  model (place g h z t) (original h z t M) (presents g h z t)

end Lift

end BMSZ.Theory.MixedParameter
