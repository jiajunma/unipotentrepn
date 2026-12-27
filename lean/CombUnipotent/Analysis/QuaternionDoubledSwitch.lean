import CombUnipotent.Analysis.QuaternionDoubledSlices

/-! # Simultaneous change of the two Witt polarizations -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

open QuaternionAxes (turn conjugate switch change)

theorem realize : ∃ S : Implementer 16, S.UnitaryFrame ∧ Duplicates switch S := by
  obtain ⟨A,hA,ha⟩ := double_turn fun i ↦ 4 ≤ i.val
  obtain ⟨B,hB,hb⟩ := double_turn fun i ↦ i.val % 4 ≠ 0
  have hd : Duplicates (turn.trans conjugate) (A.trans (B.trans B)) := ha.trans (hb.trans hb)
  have he : (turn.trans conjugate).sym = switch.sym := by
    rw [QuaternionAxes.switch_sym]
    ext1 x
    obtain ⟨q,p,z,rfl⟩ := QuaternionAxes.axis_surj x
    rw [Implementer.trans,MulEquiv.trans_apply,QuaternionAxes.turn_axis,
      QuaternionAxes.conjugate_axis,QuaternionAxes.change_axis,map_neg]
  refine ⟨_,hA.trans (hB.trans hB),?_,?_⟩
  · intro x
    rw [← he]
    exact hd.1 x
  · intro x
    rw [← he]
    exact hd.2 x

def polar := realize.choose

theorem polar_unitary : polar.UnitaryFrame := realize.choose_spec.1

theorem polar₁ (x : Point 16) : slice i₁ (polar.sym x) = change (slice i₁ x) := by
  rw [← QuaternionAxes.switch_sym]
  exact realize.choose_spec.2.1 x

theorem polar₂ (x : Point 16) : slice i₂ (polar.sym x) = change (slice i₂ x) := by
  rw [← QuaternionAxes.switch_sym]
  exact realize.choose_spec.2.2 x

def pos (q p : Column) : Column := (QuaternionAxes.bar q.1,QuaternionAxes.bar p.2)
def mom (q p : Column) : Column := (QuaternionAxes.bar p.1,-QuaternionAxes.bar q.2)

def Q (q p : Blocks) : Blocks := (pos q.1 p.1,pos q.2 p.2)
def P (q p : Blocks) : Blocks := (mom q.1 p.1,mom q.2 p.2)

theorem polar_point (q p : Blocks) (z : ℝ) :
    polar.sym (point q p z) = point (Q q p) (P q p) z := by
  apply slice_ext
  · rw [polar₁,slice₁,slice₁,QuaternionAxes.change_axis]
    rfl
  · rw [polar₂,slice₂,slice₂,QuaternionAxes.change_axis]
    rfl


end BMSZ.Analysis.Principal.Model.Doubled
