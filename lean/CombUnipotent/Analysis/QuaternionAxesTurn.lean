import CombUnipotent.Analysis.QuaternionAxesVolume
import CombUnipotent.Analysis.HeisenbergPartial

/-! # Unitary implementation of the change of quaternionic polarization -/

noncomputable section
namespace BMSZ.Analysis.QuaternionAxes
open Heisenberg MeasureTheory
open scoped InnerProductSpace

def turn : Implementer 8 := Partial.rot fun i ↦ 4 ≤ i.val

theorem turn_axis (q p : V) (z : ℝ) :
    turn.sym (axis q p z) = axis (q.1,p.2) (p.1,-q.2) z := by
  refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
  all_goals
    cases i using Fin.addCases (m := 4) (n := 4) with
    | left i =>
      simp only [turn,Partial.rot_q,Partial.rot_p,Fin.val_castAdd,show ¬ (4 ≤ i.val) from i.isLt.not_ge,ite_false,
        axis,pack_left]
    | right i =>
      simp only [turn,Partial.rot_q,Partial.rot_p,Fin.val_natAdd,Nat.le_add_right 4 i.val,ite_true,
        axis,pack_right,PiLp.neg_apply]

theorem turn_unitary : turn.UnitaryFrame := Partial.unitary _

def conjugate : Implementer 8 := Partial.reflection fun i ↦ i.val % 4 ≠ 0

theorem conjugate_axis (q p : V) (z : ℝ) :
    conjugate.sym (axis q p z) = axis (bar q.1,bar q.2) (bar p.1,bar p.2) z := by
  refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
  all_goals
    cases i using Fin.addCases (m := 4) (n := 4) with
    | left i =>
      simp [conjugate,Partial.refl_q,Partial.refl_p,axis,Nat.mod_eq_of_lt i.isLt,
        Fin.val_eq_zero_iff]
    | right i =>
      simp only [conjugate,Partial.refl_q,Partial.refl_p,Fin.val_natAdd,axis,pack_right,
        Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt,Fin.val_eq_zero_iff,bar_apply,ne_eq,ite_not]

theorem realization : ∃ T : Implementer 8, T.sym = change := by
  refine ⟨turn.trans conjugate,?_⟩
  ext1 a
  obtain ⟨q,p,z,rfl⟩ := axis_surj a
  rw [Implementer.trans,MulEquiv.trans_apply,turn_axis,conjugate_axis,change_axis,map_neg]

def switch : Implementer 8 := realization.choose

theorem switch_sym : switch.sym = change := realization.choose_spec

theorem ray_axis (q p : V) (t : ℝ) : rayPoint (pack q) (pack p) t = axis (t • q) (t • p) 0 :=
  by simp [rayPoint,axis]

theorem unitary_change (T : Implementer 8) (h : T.sym = change) : T.UnitaryFrame := by
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := pack.surjective v
  refine ⟨pack (bar x,0),pack (0,bar y),?_,?_⟩
  · intro t
    rw [h,ray_axis,change_axis]
    simp [axis,qline,← Prod.smul_mk]
  · intro t
    rw [h,← map_neg,ray_axis,change_axis]
    simp [axis,pline,← Prod.smul_mk]

theorem switch_unitary : switch.UnitaryFrame := unitary_change switch switch_sym

end BMSZ.Analysis.QuaternionAxes
