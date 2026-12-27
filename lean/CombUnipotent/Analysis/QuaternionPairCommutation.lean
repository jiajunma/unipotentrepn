import CombUnipotent.Analysis.QuaternionPairAction

/-! # Exact commutation of the two Witt-plane oscillators -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Heisenberg
open QuaternionAxes (axis axis_surj change switch switch_sym switch_unitary)
open QuaternionFrames (weights)

theorem right_diagonal (r : ℝ) (x : Point 8) :
    (rightLift (a .orthogonal r)).sym x = Heisenberg.diagonal (weights 0 r) x := by
  obtain ⟨q,p,z,rfl⟩ := axis_surj x
  rw [right_sym,MulEquiv.symm_apply_eq,QuaternionAxes.change_axis,sym_a,
    QuaternionFrames.signed_axis,QuaternionAxes.change_axis]
  simp only [map_smul,neg_zero,zero_add,smul_neg]

theorem right_scale (r : ℝ) (u : Model 8) :
    (rightLift (a .orthogonal r)).op u = scale (weights 0 r) u :=
  (rightLift _).positive_diagonal _ (right_diagonal r)
    ⟨_,exp_pos _,right_vacuum _⟩ u

theorem weight_sum (t r : ℝ) : exponents t + weights 0 r = weights t r := by
  ext i
  simp only [Pi.add_apply,exponents,weights]
  split <;> simp

theorem axis_scale (t r : ℝ) (u : Model 8) :
    op (a .symplectic t) ((rightLift (a .orthogonal r)).op u) = scale (weights t r) u := by
  rw [right_scale,op_a,← scale_add,weight_sum]

theorem axis_commute (t r : ℝ) (u : Model 8) :
    op (a .symplectic t) ((rightLift (a .orthogonal r)).op u) =
      (rightLift (a .orthogonal r)).op (op (a .symplectic t) u) := by
  rw [right_scale,right_scale,op_a,op_a,← scale_add,← scale_add,add_comm]

theorem op_mul {s : Form} (g h : Iso s) (u : Model 8) :
    op (g*h) u = op g (op h u) := (osc _).mul _ _ _

theorem axis_right_commute (t : ℝ) (h : Ostar) (u : Model 8) :
    op (a .symplectic t) ((rightLift h).op u) =
      (rightLift h).op (op (a .symplectic t) u) := by
  obtain ⟨k,l,rfl'⟩ := kak _ h
  rw [rfl',right_mul,right_mul,right_mul,right_mul,right_compact_commute,
    axis_commute,right_compact_commute]

theorem pair_commute (g : Sp) (h : Ostar) (u : Model 8) :
    op g ((rightLift h).op u) = (rightLift h).op (op g u) := by
  obtain ⟨k,l,rfl'⟩ := kak _ g
  rw [rfl',op_mul,op_mul,op_mul,op_mul,left_compact_commute l,axis_right_commute,
    left_compact_commute k]

end BMSZ.Analysis.Principal.Model.QMat
