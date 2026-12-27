import CombUnipotent.Analysis.QuaternionDoubledColumns

/-! # Commutation in the doubled phase space -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

def left (g : Sp) := symplectic.osc.atPoint g

def right (h : QFour.G) := polar.transport (orthogonal.osc.atPoint h)

theorem left_z (g : Sp) (x : Point 16) : ((left g).sym x).z = x.z := rfl

theorem polar_z (x : Point 16) : (polar.sym x).z = x.z := by
  obtain ⟨q,p,z,rfl⟩ := surj x
  rw [polar_point]
  rfl

theorem polar_right (h : QFour.G) (x : Point 16) :
    polar.sym ((right h).sym x) = (orthogonal.osc.atPoint h).sym (polar.sym x) := by
  rw [right,Implementer.transport_sym,MulEquiv.apply_symm_apply]

theorem right_z (h : QFour.G) (x : Point 16) : ((right h).sym x).z = x.z := by
  rw [← polar_z,polar_right]
  exact polar_z _

theorem columns_ext {x y : Point 16} (h : columns x = columns y) (hz : x.z = y.z) : x = y := by
  rw [columns,columns,Prod.mk.injEq] at h
  apply polar.sym.injective
  exact Point.ext (pack.symm.injective h.1) (pack.symm.injective (skew.symm.injective h.2))
    ((polar_z x).trans (hz.trans (polar_z y).symm))

def byCols (h : QFour.G) (v : Blocks × Blocks) :=
  (QFour.act h v.1,QFour.act h v.2)

theorem columns_right (h : QFour.G) (x : Point 16) :
    columns ((right h).sym x) = byCols h (columns x) := by
  rw [columns,polar_right,columns]
  obtain ⟨q,p,z,e⟩ := surj (polar.sym x)
  rw [e,Motion.sym_point]
  simp only [point,ContinuousLinearEquiv.symm_apply_apply,adjoint_action]
  rfl

theorem rows_cols (g : Sp) (h : QFour.G) (v : Blocks × Blocks) :
    byRows g (byCols h v) = byCols h (byRows g v) := by
  simp only [byRows,byCols,map_add,QFour.act_right]

theorem phase_commutation (g : Sp) (h : QFour.G) (x : Point 16) :
    (left g).sym ((right h).sym x) = (right h).sym ((left g).sym x) := by
  apply columns_ext
  · rw [left,columns_left,columns_right,columns_right,columns_left,rows_cols]
  · rw [left_z,right_z,right_z,left_z]


end BMSZ.Analysis.Principal.Model.Doubled
