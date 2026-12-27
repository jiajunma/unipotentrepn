import CombUnipotent.Analysis.QuaternionDoubledBlock

/-! # Exact commutation on Schwartz vectors in the doubled model -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

theorem left_pos (g : Sp) : ∃ b : ℝ, 0 < b ∧
    pairing ((left g).op (Vacuum.vector 16)) (Vacuum.vector 16) = b :=
  symplectic.action.vacuum_positive g

theorem right_pos (h : QFour.G) : ∃ b : ℝ, 0 < b ∧
    pairing ((right h).op (Vacuum.vector 16)) (Vacuum.vector 16) = b := by
  rw [right,Implementer.transport_vacuum _ _ polar_unitary]
  exact orthogonal.action.vacuum_positive h

theorem right_compact (k : QFour.K) :
    (right k.val).UnitaryFrame ∧ (right k.val).op (Vacuum.vector 16) = Vacuum.vector 16 :=
  ⟨(polar_unitary.trans (orth_compact k).1).trans polar_unitary.undo,
    polar.transport_fixed _ polar_unitary (orth_compact k).2⟩

theorem left_K (k : QMat.K .symplectic) (h : QFour.G) (u : Model 16) :
    (left k.val).op ((right h).op u) = (right h).op ((left k.val).op u) := by
  obtain ⟨b,hb,he⟩ := right_pos h
  exact ((right h).commute_of_fixed (left k.val) (left_compact k).2
    (he.trans_ne (Complex.ofReal_ne_zero.mpr hb.ne'))
    (fun x ↦ (phase_commutation _ _ x).symm) u).symm

theorem right_K (g : Sp) (k : QFour.K) (u : Model 16) :
    (left g).op ((right k.val).op u) = (right k.val).op ((left g).op u) := by
  obtain ⟨b,hb,he⟩ := left_pos g
  exact (left g).commute_of_fixed (right k.val) (right_compact k).2
    (he.trans_ne (Complex.ofReal_ne_zero.mpr hb.ne')) (phase_commutation _ _) u

theorem left_scale (t : ℝ) (u : Model 16) :
    (left (QMat.sp.a t)).op u = scale (pairWeight t 0) u :=
  (left _).positive_diagonal _ (left_diag t) (left_pos _) _

theorem right_scale (r : Coord 2) (u : Model 16) :
    (right (QFour.a r)).op u = scale (pairWeight 0 r) u :=
  (right _).positive_diagonal _ (right_diag r) (right_pos _) _

theorem left_mul (g h : Sp) (u : Model 16) :
    (left (g*h)).op u = (left g).op ((left h).op u) :=
  symplectic.osc.mul g h u

theorem right_mul (g h : QFour.G) (u : Model 16) :
    (right (g*h)).op u = (right g).op ((right h).op u) := by
  simp only [right,Implementer.transport_op,orthogonal.osc.mul,
    ContinuousLinearEquiv.apply_symm_apply]

theorem axis_commute (t : ℝ) (r : Coord 2) (u : Model 16) :
    (left (QMat.sp.a t)).op ((right (QFour.a r)).op u) =
      (right (QFour.a r)).op ((left (QMat.sp.a t)).op u) := by
  rw [left_scale,left_scale,right_scale,right_scale,← scale_add,← scale_add,add_comm]

theorem all_right (t : ℝ) (h : QFour.G) (u : Model 16) :
    (left (QMat.sp.a t)).op ((right h).op u) =
      (right h).op ((left (QMat.sp.a t)).op u) := by
  obtain ⟨k,j,e⟩ := QFour.kak h
  rw [e,right_mul,right_mul,right_mul,right_mul,right_K,axis_commute,right_K]

theorem commute (g : Sp) (h : QFour.G) (u : Model 16) :
    (left g).op ((right h).op u) = (right h).op ((left g).op u) := by
  obtain ⟨k,j,e⟩ := QMat.kak _ g
  change g = k.val * QMat.sp.a (QMat.sp.radial g) * j.val at e
  rw [e,left_mul,left_mul,left_mul,left_mul,left_K j,all_right,left_K k]


end BMSZ.Analysis.Principal.Model.Doubled
