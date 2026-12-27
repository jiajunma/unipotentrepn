import CombUnipotent.Analysis.QuaternionDoubledRight

/-! # The two commuting multiplications on quaternionic four-by-two matrices -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

open Witt

def other (q p : Column) : Column := (QuaternionAxes.bar q.2,QuaternionAxes.bar p.1)

theorem second_col (q p : Blocks) : skew.symm (P q p) =
    (other q.1 p.1,other q.2 p.2) := by
  change -QFour.J (P q p) = _
  simp [P,mom,other,QFour.J,QFour.J₂]

theorem row (a b : Quat) (x y : QMat.H) :
    QuaternionAxes.bar (QMat.pack.symm (mul a (QMat.pack x) + mul b (QMat.pack y))) =
    QMat.pack.symm (mul (QMat.pack (QuaternionAxes.bar x)) (adj a)) +
    QMat.pack.symm (mul (QMat.pack (QuaternionAxes.bar y)) (adj b)) := by
  apply QMat.pack.injective
  rw [QMat.pack_bar,map_add QMat.pack,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply,
    adj_add,adj_mul,adj_mul,QMat.pack_bar,QMat.pack_bar]

theorem cols (g : Sp) (q p : Column) :
    pos (QMat.act g q) (QMat.momentum g p) =
      QFour.right₂ (adj g.val.1.1) (pos q p) + QFour.right₂ (adj g.val.1.2) (other q p) ∧
    other (QMat.act g q) (QMat.momentum g p) =
      QFour.right₂ (adj g.val.2.1) (pos q p) + QFour.right₂ (adj g.val.2.2) (other q p) := by
  have hr := QMat.reverse_momentum g p
  simp only [QMat.reverseCol,QMat.Form.axis,QMat.imagAxis,one_smul,Prod.mk.injEq,
    QMat.act_eq,QMat.applyM] at hr
  simp only [pos,other,hr.1,hr.2,QMat.act_eq,QMat.applyM,row,QFour.right₂,Prod.mk_add_mk,
    and_self]

def columns (x : Point 16) : Blocks × Blocks :=
  (pack.symm (polar.sym x).q,skew.symm (pack.symm (polar.sym x).p))

theorem columns_point (q p : Blocks) (z : ℝ) :
    columns (point q p z) = (Q q p,(other q.1 p.1,other q.2 p.2)) := by
  rw [columns,polar_point]
  simp only [point,ContinuousLinearEquiv.symm_apply_apply,second_col]

def byRows (g : Sp) (v : Blocks × Blocks) : Blocks × Blocks :=
  (QFour.right (adj g.val.1.1) v.1 + QFour.right (adj g.val.1.2) v.2,
   QFour.right (adj g.val.2.1) v.1 + QFour.right (adj g.val.2.2) v.2)

theorem columns_left (g : Sp) (x : Point 16) :
    columns ((symplectic.osc.atPoint g).sym x) = byRows g (columns x) := by
  obtain ⟨q,p,z,rfl⟩ := surj x
  rw [Motion.sym_point,columns_point,columns_point]
  exact Prod.ext (Prod.ext (cols g q.1 p.1).1 (cols g q.2 p.2).1)
    (Prod.ext (cols g q.1 p.1).2 (cols g q.2 p.2).2)


end BMSZ.Analysis.Principal.Model.Doubled
