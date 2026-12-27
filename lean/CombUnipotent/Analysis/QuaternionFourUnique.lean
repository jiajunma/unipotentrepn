import CombUnipotent.Analysis.QuaternionFourKAK
import CombUnipotent.Analysis.Double

/-! # Both singular coordinates and the embedding of one plane -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open Witt Real Module
open QMat (Column)
open scoped InnerProductSpace

theorem energy (x : Space) : dot x x =
    (‖x.1.1‖ ^ 2 + ‖x.1.2‖ ^ 2) + (‖x.2.1‖ ^ 2 + ‖x.2.2‖ ^ 2) := by
  simp only [dot,QMat.dot,real_inner_self_eq_norm_sq]

theorem energy_axis (t : Coord 2) (x : Space) : dot (act (a t) x) (act (a t) x) =
    ((exp (t 0))^2 * ‖x.1.1‖^2 + (exp (-t 0))^2 * ‖x.1.2‖^2) +
    ((exp (t 1))^2 * ‖x.2.1‖^2 + (exp (-t 1))^2 * ‖x.2.2‖^2) := by
  simp only [energy,act_a,norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_pow]

theorem exp_sq {t r : ℝ} : (exp t)^2 ≤ (exp r)^2 ↔ t ≤ r := by
  rw [pow_two,pow_two,← exp_add,← exp_add,exp_le_exp]
  constructor <;> intro h <;> linarith

theorem bound_axis {t : Coord 2} (h : Sorted t) : Bounded (a t) ((exp (t 0))^2) := by
  intro x
  obtain ⟨h,h'⟩ := h
  rw [energy_axis,energy,mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (exp_sq.mpr (by linarith)) (sq_nonneg _)))
    (add_le_add (mul_le_mul_of_nonneg_right (exp_sq.mpr h) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (exp_sq.mpr (by linarith)) (sq_nonneg _)))

theorem bound_second {t : Coord 2} (h : Sorted t) (x : Space) (hx : x.1.1 = 0) :
    dot (act (a t) x) (act (a t) x) ≤ (exp (t 1))^2 * dot x x := by
  obtain ⟨h,h'⟩ := h
  rw [energy_axis,energy,hx,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_add,
    mul_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (exp_sq.mpr (by linarith)) (sq_nonneg _))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (exp_sq.mpr (by linarith)) (sq_nonneg _)))

theorem matches_first {t r : Coord 2} (h : Double (a t) r) (ht : Sorted t) :
    r 0 ≤ t 0 := by
  have e := h.bound (bound_axis ht) E
  have he : act (a r) E = exp (r 0) • E := by simp [act_a,E,fstVec]
  rw [he] at e
  change datum.dot (exp (r 0) • E) (exp (r 0) • E) ≤ _ * datum.dot E E at e
  rwa [datum.dot_smul,dot_E,mul_one,mul_one,exp_sq] at e

def planePlus : Column →ₗ[ℝ] Space where
  toFun x := ((x.1,0),(x.2,0))
  map_add' x y := by simp
  map_smul' c x := by simp

theorem planePlus_inj : Function.Injective planePlus :=
  fun _ _ h ↦ Prod.ext (congrArg (fun x ↦ x.1.1) h) (congrArg (fun x ↦ x.2.1) h)

theorem plane_lower {t : Coord 2} (h : Sorted t) (x : Column) :
    (exp (t 1))^2 * dot (planePlus x) (planePlus x) ≤
      dot (act (a t) (planePlus x)) (act (a t) (planePlus x)) := by
  have he : planePlus x = ((x.1,0),(x.2,0)) := rfl
  rw [energy_axis,energy]
  simp only [he,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (exp_sq.mpr h.1) (sq_nonneg _)) le_rfl

theorem intersection (g : G) : ∃ x, x ≠ 0 ∧ (act g (planePlus x)).1.1 = 0 := by
  let f : Column →ₗ[ℝ] QMat.H := (LinearMap.fst ℝ QMat.H QMat.H).comp
    ((LinearMap.fst ℝ Column Column).comp ((act g).toLinearEquiv.toLinearMap.comp planePlus))
  have hn : ¬ Function.Injective f := by
    intro hi
    have he := LinearMap.finrank_le_finrank_of_injective hi
    norm_num [QMat.Column,QMat.H,finrank_prod] at he
  by_contra! he
  refine hn fun x y h ↦ sub_eq_zero.mp (by_contra fun hx ↦ he _ hx ?_)
  change f (x-y) = 0
  rw [map_sub,h,sub_self]

theorem matches_second {t r : Coord 2} (h : Double (a t) r) (ht : Sorted t) (hr : Sorted r) :
    r 1 ≤ t 1 := by
  obtain ⟨k,l,e⟩ := h
  obtain ⟨x,hx,h⟩ := intersection (l⁻¹ : K).val
  have hu := bound_second ht _ h
  rw [e,act_mul,act_mul,dot_compact,dot_compact,← act_mul l.val,Subgroup.coe_inv,
    mul_inv_cancel,act_one] at hu
  have hn : 0 < dot (planePlus x) (planePlus x) := positive _ (fun h ↦
    hx (planePlus_inj (h.trans (map_zero _).symm)))
  exact exp_sq.mp (le_of_mul_le_mul_right ((plane_lower hr x).trans hu) hn)

theorem Double.compare {g : G} {t r : Coord 2} (h : Double g t) (h' : Double g r) :
    Double (a t) r := by
  obtain ⟨k,l,rfl⟩ := h
  exact h'.strip k l

theorem Double.unique {g : G} {t r : Coord 2} (h : Double g t) (h' : Double g r)
    (ht : Sorted t) (hr : Sorted r) : t = r := by
  funext i
  fin_cases i
  · exact le_antisymm (matches_first (h'.compare h) hr) (matches_first (h.compare h') ht)
  · exact le_antisymm (matches_second (h'.compare h) hr ht) (matches_second (h.compare h') ht hr)

theorem Double.coord_eq {g : G} {t : Coord 2} (h : Double g t) (ht : Sorted t) :
    coord g = t := Double.unique (kak g) h (sorted g) ht

theorem coord_one : coord 1 = 0 :=
  Double.coord_eq ⟨1,1,by simp [a_zero]⟩ ⟨le_rfl,le_rfl⟩

theorem coord_a {t : Coord 2} (h : Sorted t) : coord (a t) = t :=
  Double.coord_eq ⟨1,1,by simp⟩ h

theorem coord_compact (g : G) (k l : K) : coord (k.val * g * l.val) = coord g :=
  Double.coord_eq (Double.compact (kak g) k l) (sorted g)

theorem coord_block (g : QMat.Ostar) : coord (block (g,1)) = pad 1 (QMat.orthCoord.coord g) := by
  have h := block_double g 1
  rw [QMat.orth.radial_one] at h
  have he : ![QMat.orth.radial g,0] = pad 1 (QMat.orthCoord.coord g) := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact h.coord_eq ⟨QMat.orth.radial_nonneg _,le_rfl⟩

end BMSZ.Analysis.Principal.Model.QFour
