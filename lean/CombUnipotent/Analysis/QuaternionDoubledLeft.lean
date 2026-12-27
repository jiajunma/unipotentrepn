import CombUnipotent.Analysis.QuaternionDoubledLinear

/-! # The symplectic member acting on the two planes simultaneously -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

def symplectic : Motion Sp where
  A g := (QMat.act g).prodCongr (QMat.act g)
  B g := (QMat.momentum g).prodCongr (QMat.momentum g)
  one x := by simp [QMat.act_one]
  mul g h x := by simp [QMat.act_mul]
  adj g p q := by simp [QFour.dot,QMat.dot_momentum]
  vol g := (QMat.act_volume g).prod (QMat.act_volume g)
  cont x := (QFour.plane_cont _ x.1).prodMk (QFour.plane_cont _ x.2)

theorem left_compact (k : QMat.K .symplectic) :
    (symplectic.osc.atPoint k.val).UnitaryFrame ∧
      (symplectic.osc.atPoint k.val).op (Vacuum.vector 16) = Vacuum.vector 16 := by
  apply symplectic.isometry
  intro x y
  simp [symplectic,QFour.dot,QMat.dot_compact]

theorem left_slice (g : Sp) :
    Duplicates (QMat.lift g) (symplectic.osc.atPoint g) := by
  constructor <;> intro x
  all_goals
    obtain ⟨q,p,z,rfl⟩ := surj x
    simp only [Motion.sym_point,slice₁,slice₂,QMat.lift,QMat.sym_axis]
    rfl


end BMSZ.Analysis.Principal.Model.Doubled
