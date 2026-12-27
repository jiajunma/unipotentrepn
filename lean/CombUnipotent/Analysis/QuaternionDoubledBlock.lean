import CombUnipotent.Analysis.QuaternionDoubledSymmetry
import CombUnipotent.Analysis.QuaternionFourUnique

/-! # Restriction of the enlarged group to both block subgroups -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

theorem block_point (h : Ostar × Ostar) (q p : Blocks) (z : ℝ) :
    (orthogonal.osc.atPoint (QFour.block h)).sym (point q p z) =
      point (QMat.act h.1 q.1,QMat.act h.2 q.2)
        (QMat.momentum h.1 p.1,QMat.momentum h.2 p.2) z := by
  rw [Motion.sym_point,block_dual]
  rfl

theorem block₁ (h : Ostar × Ostar) (x : Point 16) :
    slice i₁ ((right (QFour.block h)).sym x) = (QMat.rightLift h.1).sym (slice i₁ x) := by
  apply QuaternionAxes.change.injective
  rw [← polar₁,polar_right,QMat.right_sym,MulEquiv.apply_symm_apply,← polar₁]
  obtain ⟨q,p,z,e⟩ := surj (polar.sym x)
  rw [e,block_point,slice₁,slice₁,QMat.sym_axis]

theorem block₂ (h : Ostar × Ostar) (x : Point 16) :
    slice i₂ ((right (QFour.block h)).sym x) = (QMat.rightLift h.2).sym (slice i₂ x) := by
  apply QuaternionAxes.change.injective
  rw [← polar₂,polar_right,QMat.right_sym,MulEquiv.apply_symm_apply,← polar₂]
  obtain ⟨q,p,z,e⟩ := surj (polar.sym x)
  rw [e,block_point,slice₂,slice₂,QMat.sym_axis]

open QuaternionFrames (weights)

def pairWeight (t : ℝ) (r : Coord 2) : Coord 16 :=
  Fin.append (weights t (r 0)) (weights t (r 1))

theorem weight₁ (t : ℝ) (r : Coord 2) (i : Fin 8) :
    pairWeight t r (i₁ i) = weights t (r 0) i :=
  Fin.append_left _ _ _

theorem weight₂ (t : ℝ) (r : Coord 2) (i : Fin 8) :
    pairWeight t r (i₂ i) = weights t (r 1) i :=
  Fin.append_right _ _ _

theorem slice_diagonal {w : Coord 16} {u : Coord 8} {j : Fin 8 → Fin 16}
    (h : ∀ i, w (j i) = u i) (x : Point 16) :
    slice j (Heisenberg.diagonal w x) = Heisenberg.diagonal u (slice j x) := by
  refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl <;>
    simp only [slice,Heisenberg.diagonal,MulEquiv.coe_mk,Equiv.coe_fn_mk,dilate,
      Function.comp_apply,Pi.neg_apply,h]

theorem left_diag (t : ℝ) (x : Point 16) :
    (left (QMat.sp.a t)).sym x = Heisenberg.diagonal (pairWeight t 0) x := by
  have ht (v : Point 8) : (QMat.lift (QMat.sp.a t)).sym v = Heisenberg.diagonal (weights t 0) v := by
    obtain ⟨q,p,z,rfl⟩ := QuaternionAxes.axis_surj v
    change QMat.sym (QMat.a .symplectic t) _ = _
    rw [QMat.sym_a,QuaternionFrames.signed_axis]
    simp
  apply slice_ext
  · rw [left,(left_slice _).1,slice_diagonal (weight₁ _ _),ht]
    rfl
  · rw [left,(left_slice _).2,slice_diagonal (weight₂ _ _),ht]
    rfl

theorem right_diag (r : Coord 2) (x : Point 16) :
    (right (QFour.a r)).sym x = Heisenberg.diagonal (pairWeight 0 r) x := by
  apply slice_ext
  · rw [QFour.a,block₁,slice_diagonal (weight₁ _ _)]
    exact QMat.right_diagonal (r 0) _
  · rw [QFour.a,block₂,slice_diagonal (weight₂ _ _)]
    exact QMat.right_diagonal (r 1) _


end BMSZ.Analysis.Principal.Model.Doubled
