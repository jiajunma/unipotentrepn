import CombUnipotent.Theory.TypeAPacketMatch
import CombUnipotent.Theory.GoodTowerAtlas
import CombUnipotent.Theory.InducedUnitaryTensor
import CombUnipotent.Analysis.TensorCongr

/-! # Comparing Cartan representations by pullback along the matching cover -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis (CompletedTensor pureTensor)
open InducedUnitary

namespace Langlands

variable {G H K : Type} [Group G] [Group H] [Group K]

def pull (f : G →* H) (X : Action H) : Action G where
  V := X.V
  act := X.act.comp f
  cont g := X.cont (f g)

def descend {f : G →* H} (hf : Function.Surjective f) {X Y : Action H}
    (m : Action.Match (pull f X) (pull f Y)) : Action.Match X Y where
  f := m.f
  top := m.top
  onto := m.onto
  intertwines g := by
    obtain ⟨z,rfl⟩ := hf g
    exact m.intertwines z

/-- Compare the actual exterior products on the matching cover. -/
def product {X Y : Action G} (m : Action.Match X Y) (Z : Action H) :
    Action.Match (tensor X Z) (tensor Y Z) := by
  let e := GoodTower.equivalence m
  let k := CompletedTensor.congr e (ContinuousLinearEquiv.refl ℂ Z.V)
  apply GoodTower.matchOfEquiv k
  intro g v
  have h (x : X.V) (z : Z.V) : k (pureTensor x z) = pureTensor (e x) z :=
    CompletedTensor.congr_pure _ _ _ _
  refine CompletedTensor.induct (P := fun w ↦
    k ((tensor X Z).act g w) = (tensor Y Z).act g (k w)) v
    (isClosed_eq (k.continuous.comp ((tensor X Z).cont _))
      (((tensor Y Z).cont _).comp k.continuous)) ?_ ?_
  · intro x z
    rw [tensor_pure,h,h,tensor_pure]
    exact congrArg (fun a ↦ pureTensor a (Z.act g.2 z)) (GoodTower.intertwines m g.1 x)
  · intro x y hx hy
    exact (congrArg k (map_add ((tensor X Z).act g) x y)).trans
      ((map_add k _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (((congrArg ((tensor Y Z).act g) (map_add k x y)).trans
          (map_add ((tensor Y Z).act g) _ _)).symm)))

/-- Two ways of inducing on a fixed Cartan. Only surjectivity is
needed, so the argument also applies to a nontrivial double cover. -/
def matchOnCover {ζ : G × H →* K} (h : Function.Surjective ζ)
    {X Y : Action G} {Z : Action H} {A B : Action K}
    (m : Action.Match X Y)
    (a : Action.Match (pull ζ A) (tensor X Z))
    (b : Action.Match (pull ζ B) (tensor Y Z)) : Action.Match A B :=
  descend h (TypeAPacket.compose (TypeAPacket.compose a (product m Z)) (TypeAPacket.inverse b))

end Langlands

end BMSZ.Theory
