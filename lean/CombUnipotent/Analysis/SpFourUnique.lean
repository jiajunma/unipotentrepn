import CombUnipotent.Analysis.SpFourKAK
import CombUnipotent.Analysis.QuaternionFourUnique

/-! # Both singular coordinates and the embedding of one plane -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real Module
open QMat (Column)
open QFour (E fstVec positive planePlus planePlus_inj exp_sq)

theorem axis_eq (t : Coord 2) (x : Space) : act (a t) x = QFour.act (QFour.a t) x :=
  (act_a t x).trans (QFour.act_a t x).symm

theorem bound_axis {t : Coord 2} (h : Sorted t) : Bounded (a t) ((exp (t 0))^2) := by
  intro x
  rw [axis_eq]
  exact QFour.bound_axis h x

theorem bound_second {t : Coord 2} (h : Sorted t) (x : Space) (hx : x.1.1 = 0) :
    dot (act (a t) x) (act (a t) x) ≤ (exp (t 1))^2 * dot x x := by
  rw [axis_eq]
  exact QFour.bound_second h x hx

theorem dot_E : datum.dot E E = 1 := QFour.dot_E

theorem matches_first {t r : Coord 2} (h : Double (a t) r) (ht : Sorted t) :
    r 0 ≤ t 0 := by
  have e := h.bound (bound_axis ht) E
  have he : act (a r) E = exp (r 0) • E := by simp [act_a,E,fstVec]
  rw [he] at e
  change datum.dot (exp (r 0) • E) (exp (r 0) • E) ≤ _ * datum.dot E E at e
  rwa [datum.dot_smul,dot_E,mul_one,mul_one,exp_sq] at e

theorem plane_lower {t : Coord 2} (h : Sorted t) (x : Column) :
    (exp (t 1))^2 * dot (planePlus x) (planePlus x) ≤
      dot (act (a t) (planePlus x)) (act (a t) (planePlus x)) := by
  rw [axis_eq]
  exact QFour.plane_lower h x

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

theorem coord_block (g : QMat.Sp) : coord (block (g,1)) = pad 1 (QMat.spCoord.coord g) := by
  have h := block_double g 1
  rw [QMat.sp.radial_one] at h
  have he : ![QMat.sp.radial g,0] = pad 1 (QMat.spCoord.coord g) := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact h.coord_eq ⟨QMat.sp.radial_nonneg _,le_rfl⟩

end BMSZ.Analysis.Principal.Model.SpFour
