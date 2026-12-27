import CombUnipotent.Analysis.QuaternionDoubledSpectrum

/-! # Signed dilation and the product of the two plane vacuum coefficients -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

theorem weight_add (t : ℝ) (r : Coord 2) :
    pairWeight t 0 + pairWeight 0 r = pairWeight t r := by
  funext i
  cases i using Fin.addCases (m := 8) (n := 8) with
  | left i =>
    change pairWeight t 0 (i₁ i) + pairWeight 0 r (i₁ i) = pairWeight t r (i₁ i)
    simp only [weight₁,QuaternionFrames.weights,Pi.zero_apply]
    split <;> simp
  | right i =>
    change pairWeight t 0 (i₂ i) + pairWeight 0 r (i₂ i) = pairWeight t r (i₂ i)
    simp only [weight₂,QuaternionFrames.weights,Pi.zero_apply]
    split <;> simp

theorem radial_op (r : Coord 2) (t : ℝ) (u : Model 16) :
    (joint (radial r t)).op u = scale (pairWeight t r) u := by
  rw [joint_op,radial,left_scale,right_scale,← scale_add,weight_add]

theorem radial_sym (r : Coord 2) (t : ℝ) (x : Point 16) :
    (joint (radial r t)).sym x = Heisenberg.diagonal (pairWeight t r) x := by
  rw [joint_sym,radial,left_diag,right_diag]
  simp only [Heisenberg.diagonal,MulEquiv.coe_mk,Equiv.coe_fn_mk,← dilate_add,
    ← neg_add,add_comm (pairWeight 0 r) (pairWeight t 0),weight_add]

theorem vacuum_product (p : Pair) :
    osc.vacuum p = ((∏ i, RankOne.overlap
      (pairWeight (QMat.sp.radial p.2) (QFour.coord p.1) i)) : ℝ) := by
  obtain ⟨k,j,h⟩ := decomposition p
  rw [Oscillator.vacuum_eq]
  conv_lhs => rw [h,osc.mul,osc.mul]
  change pairing ((joint (incl k)).op ((joint (radial _ _)).op
    ((joint (incl j)).op (Vacuum.vector 16)))) (Vacuum.vector 16) = _
  rw [compact_fixed,radial_op]
  conv_lhs => rhs; rw [← compact_fixed k]
  rw [(joint (incl k)).iso]
  simpa only [one_mul,one_smul] using
    vacuum_coefficient (pairWeight (QMat.sp.radial p.2) (QFour.coord p.1)) 1


end BMSZ.Analysis.Principal.Model.Doubled
