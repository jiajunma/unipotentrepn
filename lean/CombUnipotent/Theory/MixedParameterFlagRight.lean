import CombUnipotent.Theory.MixedParameterFlagResult

/-! # Changing the good representative in a normalized model -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open InducedUnitary
open Analysis (CompletedTensor pureTensor)
namespace Flag

variable {G H J : Type} [_root_.Group G] [_root_.Group H] [_root_.Group J]

def rightProduct {X Y : Action G} (m : Action.Match X Y) (Z : Action H) :
    Action.Match (tensor Z X) (tensor Z Y) := by
  let e := GoodTower.equivalence m
  let k := CompletedTensor.congr (ContinuousLinearEquiv.refl ℂ Z.V) e
  apply GoodTower.matchOfEquiv k
  intro g v
  have h (z : Z.V) (x : X.V) : k (pureTensor z x) = pureTensor z (e x) :=
    CompletedTensor.congr_pure _ _ _ _
  refine CompletedTensor.induct (P := fun w ↦
    k ((tensor Z X).act g w) = (tensor Z Y).act g (k w)) v
    (isClosed_eq (k.continuous.comp ((tensor Z X).cont _))
      (((tensor Z Y).cont _).comp k.continuous)) ?_ ?_
  · intro z x
    rw [tensor_pure,h,h,tensor_pure]
    exact congrArg (fun a ↦ pureTensor (Z.act g.1 z) a) (GoodTower.intertwines m g.2 x)
  · intro x y hx hy
    exact (congrArg k (map_add ((tensor Z X).act g) x y)).trans
      ((map_add k _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (((congrArg ((tensor Z Y).act g) (map_add k x y)).trans
          (map_add ((tensor Z Y).act g) _ _)).symm)))

end Flag

theorem induces.matching {s : Kind} {q : Bool} {xs : DualPart}
    {G H : Type} [_root_.Group G] [_root_.Group H]
    {X X' : Action (GLUnitary.Group q xs)} {Y Y' : Action H} {Z : Action G}
    (d : induces s X Y Z) (a : Action.Match X X') (b : Action.Match Y Y') :
    induces s X' Y' Z := by
  unfold induces at *
  split at d
  · rename_i hs
    rw [ite_eq_left hs]
    obtain ⟨h,p⟩ := d
    have m := TypeAPacket.compose (Langlands.product (Flag.twisted h a) Y)
      (Flag.rightProduct b (GLUnitary.covered h X'))
    exact ⟨h,⟨Flag.changeTensor p.some m⟩⟩
  · rename_i hs
    rw [ite_eq_right hs]
    exact ⟨Flag.changeTensor d.some
      (TypeAPacket.compose (Langlands.product a Y) (Flag.rightProduct b X'))⟩

end BMSZ.Theory.MixedParameter
