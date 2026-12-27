import CombUnipotent.Theory.MixedParameterFlagSource
import CombUnipotent.Theory.InductionCartanPull

/-! # Transporting a normalized model in its linear factor -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag

open InducedUnitary

variable {G H J : Type} [_root_.Group G] [_root_.Group H] [_root_.Group J]
  {X X' : Action G} {Y : Action H} {Z : Action J}

def changeTensor {Y' : Action H} (m : InducedUnitary.Model X Y Z)
    (e : Action.Match (tensor X Y) (tensor X' Y')) : InducedUnitary.Model X' Y' Z where
  K := m.K
  dk := m.dk
  picture := {
    eval := fun k ↦ e.f.toLinearMap.comp (m.picture.eval k)
    joint := e.f.continuous.comp m.picture.joint
    separates := fun x hx ↦ m.picture.separates x (fun k ↦
      e.top.injective ((hx k).trans (map_zero e.f).symm))
    κ := m.picture.κ
    levi := m.picture.levi
    j := m.picture.j
    translate := by
      intro g x k
      change e.f (m.picture.eval k (Z.act g x)) = _
      rw [m.picture.translate,map_smul,e.intertwines]
      rfl
    jac := m.picture.jac }
  point := m.point
  dense := e.onto.denseRange.comp m.dense e.f.continuous

theorem changeLinear (h : Normalized X Y Z) (e : Action.Match X X') : Normalized X' Y Z :=
  ⟨changeTensor h.some (Langlands.product e Y)⟩

def twisted {q : Bool} {xs : DualPart} (h : q = false)
    {A B : Action (GLUnitary.Group q xs)} (e : Action.Match A B) :
    Action.Match (GLUnitary.covered h A) (GLUnitary.covered h B) := by
  subst q
  refine ⟨e.f,?_,e.top,e.onto⟩
  intro g x
  change e.f (GLUnitary.chi _ g • A.act (GLUnitary.projection _ g) x) =
    GLUnitary.chi _ g • B.act (GLUnitary.projection _ g) (e.f x)
  exact (map_smul e.f _ _).trans
    (congrArg (fun a : B.V ↦ GLUnitary.chi _ g • a) (e.intertwines (GLUnitary.projection _ g) x))

end Flag

end BMSZ.Theory.MixedParameter
