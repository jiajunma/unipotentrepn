import CombUnipotent.Analysis.SpFourTopology
import CombUnipotent.Analysis.QuaternionFourHCBound

/-! # Compact quaternionic flags in signature (2,2) -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real
open QMat (pack)
open QFour (E F U spaceForm form_E form_F form_U cross)

def wall (t : ℝ) := a ![t,0]
def compactRow (k : K) := act k.val⁻¹ E

theorem compact_form (k : K) (x y : Space) :
    form (act k.val x) (act k.val y) = form x y := by
  have h := form_act k.val x (J y)
  rwa [commute_J,JJ,JJ] at h

theorem form_move (k : K) (x y : Space) :
    form x (act k.val y) = form (act k.val⁻¹ x) y := by
  have h := compact_form k (act k.val⁻¹ x) y
  rwa [← act_mul,mul_inv_cancel,act_one] at h

theorem row_one (k : K) (x : Space) :
    pack (act k.val x).1.1 = adj (QFour.form x (act k.val⁻¹ E)) := by
  rw [← form_E]
  exact (form_move k E x).trans (spaceForm.flip _ _)

theorem row_two (k : K) (x : Space) :
    pack (act k.val x).1.2 = adj (QFour.form x (J (act k.val⁻¹ E))) := by
  rw [← form_F,← show act k.val⁻¹ (J E) = J (act k.val⁻¹ E) from commute_J k⁻¹ E,
    show J E = F from rfl]
  exact (form_move k F x).trans (spaceForm.flip _ _)

theorem cross_J (x : Space) : form x (J x) = cross x + adj (cross x) := by
  simp only [form,QFour.form,J,J₂,QFour.pair,cross,adj_add,adj_mul,QMat.adj_adj]
  abel

theorem row_unit (k : K) : dot (compactRow k) (compactRow k) = 1 :=
  (dot_compact k⁻¹ E E).trans dot_E

theorem wall_apply (t : ℝ) (x : Space) :
    act (wall t) x = QFour.act (QFour.wall t) x := axis_eq _ _

theorem wall_form (t : ℝ) (x y : Space) :
    form (act (wall t) x) (act (wall t) y) = form x y +
      (exp (2*t)-1) • mul (adj (pack x.1.1)) (pack y.1.1) +
      (exp (-2*t)-1) • mul (adj (pack x.1.2)) (pack y.1.2) := by
  rw [wall_apply,wall_apply]
  exact QFour.wall_form _ _ _

theorem wall_length (t : ℝ) (x : Space) :
    dot (act (wall t) x) (act (wall t) x) = dot x x +
      (exp (2*t)-1)*size (pack x.1.1) + (exp (-2*t)-1)*size (pack x.1.2) := by
  rw [wall_apply]
  exact QFour.wall_length _ _

theorem cross_le (x : Space) : 2 * √(size (cross x)) ≤ dot x x := by
  have hl (u v : Quat) : 2 * √(size (mul (adj u) v)) ≤ size u + size v := by
    rw [size_mul,size_adj]
    have h := Real.sq_sqrt (mul_nonneg (size_nonneg u) (size_nonneg v))
    nlinarith [size_nonneg u,size_nonneg v,sq_nonneg (size u-size v)]
  have he (u v : Quat) : √(size (u+v)) ≤ √(size u)+√(size v) := by
    have h (d : Quat) : √(size d) = ‖pack.symm d‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (pack.symm d)),← QFour.pack_size,
        pack.apply_symm_apply]
    rw [h,h,h,map_add]
    exact norm_add_le _ _
  rw [dot,QFour.energy,← QFour.pack_size,← QFour.pack_size,← QFour.pack_size,← QFour.pack_size,cross]
  exact (mul_le_mul_of_nonneg_left (he _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [mul_add]; exact add_le_add (hl _ _) (hl _ _))

end BMSZ.Analysis.Principal.Model.SpFour
