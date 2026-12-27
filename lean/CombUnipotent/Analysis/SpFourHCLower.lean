import CombUnipotent.Analysis.SpFourHCWeight

/-! # Lower Harish-Chandra estimate on the entire closed rank-two chamber -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real
open QMat (pack)
open QFour (E U spaceForm pair area_EU)

theorem area_positive (g : G) : 0 < areaSq g := by
  have h : 0 < spaceForm.area E U := by rw [area_EU]; exact zero_lt_one
  have hp : E ≠ 0 := by
    intro hz
    rw [hz,Hermitian.area,spaceForm.zero_left] at h
    simp [size] at h
  have hg : g E ≠ 0 := fun he ↦ hp (datum.injective g (he.trans (datum.zero_apply g).symm))
  obtain ⟨q,hq⟩ := spaceForm.perpendicular hg (g U)
  have hn : g U + QFour.datum.R q (g E) ≠ 0 := by
    intro he
    have h₁ : U + QFour.datum.R q E = 0 := datum.injective g (by
      change g (U + datum.R q E) = _
      rw [datum.add_apply,datum.comm,datum.zero_apply]; exact he)
    rw [← spaceForm.area_shear E U q,h₁] at h
    simp [Hermitian.area,spaceForm.zero,size] at h
  change 0 < spaceForm.area (g E) (g U)
  rw [← spaceForm.area_shear (g E) (g U) q,spaceForm.area_orth hq]
  exact mul_pos (datum.pos _ hg) (datum.pos _ hn)

theorem first_positive (g : G) : 0 < firstSq g := by
  have he : E ≠ 0 := by
    intro h
    have := dot_E
    rw [h,map_zero] at this
    exact zero_ne_one this
  exact datum.pos (g E) (fun h ↦ he (datum.injective g (h.trans (datum.zero_apply g).symm)))

theorem weight_cont : Continuous weight := by
  have hc (x : Space) : Continuous fun g : G ↦ act g x := by
    have h := act_cont.comp (continuous_id'.prodMk (continuous_const (y := x)))
    exact h
  have hn : Continuous size := by unfold size; fun_prop
  have he : Continuous (fun p : Space × Space ↦ form p.1 p.2) := by
    unfold form QFour.form pair mul adj
    fun_prop
  have h₁ : Continuous firstSq := datum.energy_cont.comp (hc E)
  have h₂ : Continuous secondSq := datum.energy_cont.comp (hc U)
  have h₄ := he.comp ((hc E).prodMk (hc U))
  have h₅ := hn.comp h₄
  have h₃ : Continuous areaSq := (h₁.mul h₂).sub h₅
  exact ((h₁.pow 2).mul (h₃.sqrt.pow 3)).inv₀ fun g ↦
    (mul_pos (pow_pos (first_positive g) 2) (pow_pos (sqrt_pos_of_pos (area_positive g)) 3)).ne'

theorem weight_pos (g : G) : 0 < weight g :=
  inv_pos.mpr (mul_pos (pow_pos (first_positive g) 2) (pow_pos (sqrt_pos_of_pos (area_positive g)) 3))

theorem area_axis_bound {t : Coord 2} (ht : Sorted t) {x y : Space}
    (h : spaceForm.area x y = 1) (hy : y.1.1 = 0) :
    spaceForm.area (act (a t) x) (act (a t) y) ≤ (exp (t 0 + t 1))^2 := by
  rw [axis_eq,axis_eq]
  exact QFour.area_axis_bound ht h hy

theorem compact_area (k : K) : spaceForm.area (k.val E) (k.val U) = 1 := by
  have he : spaceForm.h (k.val E) (k.val U) = spaceForm.h E U := compact_form k E U
  have hd (x : Space) : QFour.datum.dot (k.val x) (k.val x) = QFour.datum.dot x x :=
    dot_compact k _ _
  rw [Hermitian.area,he,hd,hd]
  exact area_EU

theorem area_bound {t : Coord 2} (ht : Sorted t) (k : K) :
    areaSq (a t * k.val) ≤ (exp (t 0 + t 1))^2 := by
  let x := k.val E
  let y := k.val U
  have h : spaceForm.area x y = 1 := compact_area k
  change spaceForm.area ((a t) x) ((a t) y) ≤ _
  by_cases hx : x.1.1 = 0
  · rw [spaceForm.area_swap]
    exact area_axis_bound ht ((spaceForm.area_swap y x).trans h) hx
  obtain ⟨p,hp,_⟩ := Hermitian.inverse (pack x.1.1)
    (fun he ↦ hx (pack.injective (he.trans (map_zero _).symm)))
  let q := mul p (-pack y.1.1)
  have hy : (y + datum.R q x).1.1 = 0 := by
    apply pack.injective
    change pack (y + right q x).1.1 = _
    rw [Prod.fst_add,Prod.fst_add,map_add,right,QFour.right,QFour.right₂,pack.apply_symm_apply]
    unfold q
    rw [mul_assoc',hp,QMat.e_mul,add_neg_cancel,map_zero]
  have hs := (spaceForm.area_shear x y q).trans h
  have hb := area_axis_bound ht hs hy
  change spaceForm.area ((a t) x) ((a t) (y + datum.R q x)) ≤ _ at hb
  rw [datum.add_apply,datum.comm] at hb
  exact (spaceForm.area_shear _ _ q).symm.le.trans hb

theorem chamber_lower {t : Coord 2} (ht : Sorted t) (k : K) :
    exp (-(7*t 0+3*t 1)) ≤ weight (a t * k.val) := by
  have he : firstSq (a t * k.val) ≤ (exp (t 0))^2 := by
    rw [firstSq,act_mul]
    have hh := bound_axis ht (act k.val E)
    rwa [dot_compact,show dot E E = 1 from dot_E,mul_one] at hh
  have hv : √(areaSq (a t * k.val)) ≤ exp (t 0 + t 1) :=
    sqrt_le_iff.mpr ⟨(exp_pos _).le,area_bound ht k⟩
  have hi := mul_le_mul (pow_le_pow_left₀ (first_positive _).le he 2) (pow_le_pow_left₀ (sqrt_nonneg _) hv 3)
    (by positivity) (by positivity)
  have he' : (exp (t 0)^2)^2 * exp (t 0+t 1)^3 = exp (7*t 0+3*t 1) := by
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_natCast_mul,← exp_add]
    congr 1
    ring
  rw [he'] at hi
  rw [exp_neg,weight,inv_eq_one_div,inv_eq_one_div]
  exact one_div_le_one_div_of_le (mul_pos (pow_pos (first_positive _) 2)
    (pow_pos (sqrt_pos_of_pos (area_positive _)) 3)) hi

end BMSZ.Analysis.Principal.Model.SpFour
