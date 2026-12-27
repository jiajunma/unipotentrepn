import CombUnipotent.Theory.MixedParameterDirectResult

/-! # The original smooth action in the coordinates of the representation atlas -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Lift
variable {T : Tower} {C : Charts T} {S : Stage} {s : Kind} {z : Signs}
  (u : Position C S s z) (X : Smooth S)

def action : Action (T.G s z) where
  V := X.E
  act := {
    toFun g := (X.π (u.group.symm g)).toLinearMap
    map_one' := by rw [map_one,map_one]; rfl
    map_mul' g h := by rw [map_mul,map_mul]; rfl }
  cont g := (X.π _).continuous

theorem formula (g : S.G) (x : X.E) :
    (action u X).act (u.group g) x = X.π g x := by
  change X.π (u.group.symm (u.group g)) x = _
  rw [u.group.symm_apply_apply]

def model {a : T.A} (h : C.Presents X a) : Action.Match (action u X) (T.rep s z a) := by
  have q := (u.presents.mp h).2
  apply GoodTower.matchOfEquiv q.choose
  intro g x
  obtain ⟨g,rfl⟩ := u.group.surjective g
  exact (congrArg q.choose (formula u X g x)).trans (q.choose_spec g x)

def same {G : Type} [_root_.Group G] (Y : Action G) : Action.Match Y Y :=
  GoodTower.matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)

end Lift

end BMSZ.Theory.MixedParameter
