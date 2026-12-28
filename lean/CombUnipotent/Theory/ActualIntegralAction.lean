import CombUnipotent.Theory.ActualIntegralCatalog

/-! # The computed cycle on an arbitrary action in a labelled class -/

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
open FinalTwist Orbit.MYD _root_.ILS
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {y : T.A} {v : MarkedCycle}

namespace IntegralLabel
open GoodTower

variable {S : Stage} (u : Position C S s z) {Y : Action (T.G s z)}

theorem representative (h : C.Has S.rows s z y v) :
    S.cycles.has (u.pull (T.rep s z y)) v := by
  obtain ⟨hS,rfl,rfl⟩ := u
  obtain ⟨A,hA,hr,hk,hz,hv⟩ := h
  have he : A = background S := C.fixed hA hS hr hk hz
  subst A
  exact hv

theorem actual (h : C.Has S.rows s z y v) (i : Action.Match (T.rep s z y) Y) :
    S.cycles.has (u.pull Y) v :=
  Associated.via (representative u h) (GoodTower.equivalence i)
    (fun g x ↦ GoodTower.intertwines i (u.group g) x)

theorem on_action {p : Paint S.rows} {e : Fin 2}
    (h : GoodIntegral.Matched M C s z y v p e) (d : CharacterLaw (M.obj p))
    (i : Action.Match (T.rep s z y) Y) : S.cycles.has (u.pull Y) v := by
  apply actual u _ i
  obtain ⟨R,hh,hk⟩ := h
  subst p e
  have h₁ : R.e.val < twists S.rows R.p.kind := by rw [R.kind];exact R.allowed
  have ha := M.cycle _ _ h₁ d
  rw [R.predicted] at ha
  have hx := R.presents.has ha
  rw [(M.labels R.p).rows,(M.labels R.p).kind,(M.labels R.p).sign,R.kind,R.sign] at hx
  exact hx

end IntegralLabel

end BMSZ.Theory
