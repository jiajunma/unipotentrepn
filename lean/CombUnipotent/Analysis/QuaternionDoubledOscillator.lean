import CombUnipotent.Analysis.QuaternionDoubledCommutation
import CombUnipotent.Analysis.QuaternionFourAxis

/-! # The sixteen-variable oscillator of the enlarged pair -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

abbrev Pair := QFour.G × Sp
abbrev Compact := QFour.K × QMat.K .symplectic

def incl (k : Compact) : Pair := (k.1,k.2)

def radial (r : Coord 2) (t : ℝ) : Pair := (QFour.a r,QMat.sp.a t)

theorem decomposition (p : Pair) :
    ∃ k j : Compact, p =
      incl k * radial (QFour.coord p.1) (QMat.sp.radial p.2) * incl j := by
  obtain ⟨u,v,h⟩ := QFour.kak p.1
  obtain ⟨i,j,e⟩ := QMat.kak _ p.2
  exact ⟨(u,i),(v,j),Prod.ext h e⟩

def joint (p : Pair) := (right p.1).trans (left p.2)

theorem joint_op (p : Pair) (u : Model 16) :
    (joint p).op u = (left p.2).op ((right p.1).op u) := rfl

theorem joint_sym (p : Pair) (x : Point 16) :
    (joint p).sym x = (left p.2).sym ((right p.1).sym x) := rfl

theorem left_sym_mul (g h : Sp) (x : Point 16) :
    (left (g*h)).sym x = (left g).sym ((left h).sym x) := symplectic.action.sym_mul g h x

theorem right_sym_mul (g h : QFour.G) (x : Point 16) :
    (right (g*h)).sym x = (right g).sym ((right h).sym x) := by
  simp only [right,Implementer.transport_sym,MulEquiv.apply_symm_apply]
  rw [Motion.osc,orthogonal.action.sym_mul]

theorem joint_mul (p q : Pair) (x : Point 16) :
    (joint (p*q)).sym x = (joint p).sym ((joint q).sym x) := by
  simp only [joint_sym,Prod.fst_mul,Prod.snd_mul,left_sym_mul,right_sym_mul]
  rw [phase_commutation q.2 p.1]

theorem strong (u : Model 16) : Continuous fun p ↦ (joint p).op u := by
  have hj := QMat.local_joint (fun g : Sp ↦ (left g).op.toContinuousLinearMap)
    symplectic.osc.strong
  change Continuous (fun p : Model 16 × Sp ↦ (left p.2).op p.1) at hj
  have hr : Continuous (fun h ↦ (right h).op u) := by
    simp only [right,Implementer.transport_op]
    exact polar.op.symm.continuous.comp (orthogonal.osc.strong _)
  have hp : Continuous (fun p : Pair ↦ ((right p.1).op u,p.2)) :=
    (hr.comp continuous_fst).prodMk continuous_snd
  simpa only [joint_op,Function.comp_def] using hj.comp hp

def osc : Oscillator Pair 16 where
  atPoint := joint
  one u := by
    rw [joint_op,Prod.fst_one,Prod.snd_one,right,Implementer.transport_op,orthogonal.osc.one,
      ContinuousLinearEquiv.symm_apply_apply]
    exact symplectic.osc.one u
  mul p q u := by
    simp only [joint_op,Prod.fst_mul,Prod.snd_mul,left_mul,right_mul]
    rw [commute q.2]
  strong := strong

theorem compact_frame (k : Compact) : (joint (incl k)).UnitaryFrame :=
  (right_compact k.1).1.trans (left_compact k.2).1

theorem compact_fixed (k : Compact) : (joint (incl k)).op (Vacuum.vector 16) = Vacuum.vector 16 := by
  rw [joint_op,incl]
  exact (congrArg (left k.2.val).op (right_compact k.1).2).trans (left_compact k.2).2


end BMSZ.Analysis.Principal.Model.Doubled
