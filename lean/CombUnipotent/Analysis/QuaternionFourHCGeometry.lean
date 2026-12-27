import CombUnipotent.Analysis.QuaternionFourTopology
import CombUnipotent.Analysis.WallHCWeight

/-! # The row of a compact quaternionic operator controlling the two Gram volumes -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open Witt Real
open QMat (H pack)
open scoped InnerProductSpace

def U : Space := (0,fstVec)
def wall (t : ℝ) := a ![t,0]

theorem pack_size (x : H) : size (pack x) = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,QMat.dot_one,QMat.adj_self_mul]
  simp only [center,Complex.ofReal_re]

theorem size_scalar (x : Quat) : x.1.re^2 ≤ size x := by
  rw [size,QMat.norm_formula,QMat.norm_formula]
  nlinarith [sq_nonneg x.1.im,sq_nonneg x.2.re,sq_nonneg x.2.im]

theorem form_U (x : Space) : form U x = pack x.2.1 := by
  simp [form,U,fstVec,pair,QMat.adj_e,QMat.adj_zero,QMat.e_mul,QMat.zero_mul]

theorem form_adj (x y : Space) : form x y = adj (form y x) := spaceForm.flip y x

theorem form_act (k : K) (x y : Space) :
    form x (act k.val y) = form (act k.val⁻¹ x) y := by
  have h : form (act k.val (act k.val⁻¹ x)) (act k.val y) = form (act k.val⁻¹ x) y :=
    spaceForm.compact k _ _
  rwa [← act_mul,mul_inv_cancel,act_one] at h

theorem act_J (k : K) (x : Space) : act k.val (J x) = J (act k.val x) :=
  datum.compact_J k x

theorem row_one (k : K) (x : Space) :
    pack (act k.val x).1.1 = adj (form x (act k.val⁻¹ E)) := by
  rw [← form_E,form_act,form_adj]

theorem row_two (k : K) (x : Space) :
    pack (act k.val x).1.2 = -adj (form x (J (act k.val⁻¹ E))) := by
  rw [← form_F,form_act,form_adj]
  have h : act k.val⁻¹ F = -J (act k.val⁻¹ E) := by
    rw [← show act k.val⁻¹ (J E) = J (act k.val⁻¹ E) from act_J k⁻¹ E,J_E,map_neg,neg_neg]
  rw [h,show ∀ y, form x (-y) = -form x y from spaceForm.neg x]
  simp only [adj,Prod.fst_neg,Prod.snd_neg,map_neg,Prod.neg_mk]

def cross (x : Space) : Quat :=
  mul (adj (pack x.1.1)) (pack x.1.2) + mul (adj (pack x.2.1)) (pack x.2.2)

theorem cross_J (x : Space) : form x (J x) = cross x - adj (cross x) := by
  have hn (z q : Quat) : mul z (-q) = -mul z q := by
    simpa only [neg_one_smul] using mul_smul_right (-1) z q
  simp only [form,J,J₂,pair,cross,map_neg,hn,adj_add,adj_mul,QMat.adj_adj]
  abel

theorem real_pair_le (a b : Quat) :
    2 * |(mul (adj a) b).1.re| ≤ size a + size b := by
  have h := size_scalar (mul (adj a) b)
  rw [size_mul,size_adj] at h
  have hs := size_nonneg a
  have ht := size_nonneg b
  have he : |(mul (adj a) b).1.re| ^ 2 ≤ size a * size b := by rwa [sq_abs]
  nlinarith [sq_nonneg (size a - size b)]

theorem cross_le (x : Space) : 2 * |(cross x).1.re| ≤ dot x x := by
  simp only [cross,Prod.fst_add,Complex.add_re,energy,← pack_size]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num))
  rw [mul_add]
  exact add_le_add (real_pair_le _ _) (real_pair_le _ _)

theorem cross_real {x : Space} (h : form x (J x) = 0) :
    cross x = center (cross x).1.re := by
  rw [cross_J,sub_eq_zero] at h
  exact (QMat.self_adj h.symm).symm

theorem cross_size {x : Space} (h : form x (J x) = 0) :
    size (cross x) = |(cross x).1.re| ^ 2 := by
  conv_lhs => rw [cross_real h]
  simp [size,center]

def compactRow (k : K) := act k.val⁻¹ E

theorem row_unit (k : K) : dot (compactRow k) (compactRow k) = 1 :=
  (dot_compact k⁻¹ E E).trans dot_E

theorem row_null (k : K) : form (compactRow k) (J (compactRow k)) = 0 :=
  (spaceForm.invariance k.val⁻¹ E E).trans null_E

theorem wall_form (t : ℝ) (x y : Space) :
    form (act (wall t) x) (act (wall t) y) = form x y +
      (exp (2*t)-1) • mul (adj (pack x.1.1)) (pack y.1.1) +
      (exp (-2*t)-1) • mul (adj (pack x.1.2)) (pack y.1.2) := by
  simp only [wall,act_a,Matrix.cons_val_zero,Matrix.cons_val_one,neg_zero,exp_zero,one_smul,
    form,pair,map_smul,adj_smul,mul_smul_left,mul_smul_right,smul_smul,← exp_add,
    show t+t=2*t by ring,show -t + -t = -2*t by ring]
  module

theorem wall_length (t : ℝ) (x : Space) :
    dot (act (wall t) x) (act (wall t) x) = dot x x +
      (exp (2*t)-1)*size (pack x.1.1) + (exp (-2*t)-1)*size (pack x.1.2) := by
  have he (z : Space) : dot z z = (form z z).1.re := (spaceForm.re z z).symm
  rw [he,wall_form,QMat.adj_self_mul,QMat.adj_self_mul]
  simp only [Prod.fst_add,Prod.smul_fst,Complex.add_re,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,center,zero_mul,sub_zero]
  rw [← he]

end BMSZ.Analysis.Principal.Model.QFour
