import CombUnipotent.Analysis.QuaternionFourHCArea

/-! # Lower Harish-Chandra estimate on the entire closed rank-two chamber -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open Witt Real
open QMat (pack)

theorem dot_U : datum.dot U U = 1 := by
  change QMat.dot 0 0 + QMat.dot fstVec fstVec = 1
  rw [add_comm]
  exact dot_E

theorem area_EU : spaceForm.area E U = 1 := by
  have h : spaceForm.h E U = 0 := (form_E U).trans (map_zero _)
  rw [spaceForm.area_orth h,dot_E,dot_U,mul_one]

theorem area_positive (g : G) : 0 < areaSq g :=
  spaceForm.area_pos (by rw [area_EU]; exact zero_lt_one) g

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
    unfold form pair mul adj
    fun_prop
  have h₁ : Continuous firstSq := datum.energy_cont.comp (hc E)
  have h₂ : Continuous secondSq := datum.energy_cont.comp (hc U)
  have h₄ := he.comp ((hc E).prodMk (hc U))
  have h₅ := hn.comp h₄
  have h₃ : Continuous areaSq := (h₁.mul h₂).sub h₅
  exact ((h₁.pow 2).mul h₃.sqrt).inv₀ fun g ↦
    (mul_pos (pow_pos (first_positive g) 2) (sqrt_pos_of_pos (area_positive g))).ne'

theorem weight_pos (g : G) : 0 < weight g :=
  inv_pos.mpr (mul_pos (pow_pos (first_positive g) 2) (sqrt_pos_of_pos (area_positive g)))

theorem area_axis_bound {t : Coord 2} (ht : Sorted t) {x y : Space}
    (h : spaceForm.area x y = 1) (hy : y.1.1 = 0) :
    spaceForm.area (act (a t) x) (act (a t) y) ≤ (exp (t 0 + t 1))^2 := by
  have hn : y ≠ 0 := by
    rintro rfl
    simp [Hermitian.area,spaceForm.zero,size] at h
  obtain ⟨q,hq⟩ := spaceForm.perpendicular hn x
  let u := x + datum.R q y
  have he : dot y y * dot u u = 1 := by
    change datum.dot y y * datum.dot u u = 1
    rw [← spaceForm.area_orth hq,spaceForm.area_shear,spaceForm.area_swap,h]
  have hs : spaceForm.area (act (a t) x) (act (a t) y) =
      spaceForm.area (act (a t) y) (act (a t) u) := by
    change spaceForm.area ((a t) x) ((a t) y) =
      spaceForm.area ((a t) y) ((a t) (x + datum.R q y))
    rw [datum.add_apply,datum.comm,spaceForm.area_shear,spaceForm.area_swap]
  rw [hs]
  refine (spaceForm.area_le _ _).trans ?_
  have hi := mul_le_mul (bound_second ht y hy) (bound_axis ht u)
    (show 0 ≤ dot (act (a t) u) (act (a t) u) from datum.nonneg _)
    (mul_nonneg (sq_nonneg _) (show 0 ≤ dot y y from datum.nonneg _))
  refine hi.trans_eq ?_
  rw [mul_mul_mul_comm,he,mul_one,exp_add,mul_pow,mul_comm]

theorem compact_area (k : K) : spaceForm.area (k.val E) (k.val U) = 1 := by
  rw [Hermitian.area,spaceForm.compact,(datum.mem_K _).mp k.property,
    (datum.mem_K _).mp k.property]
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
    rw [Prod.fst_add,Prod.fst_add,map_add,right,right₂,pack.apply_symm_apply]
    unfold q
    rw [mul_assoc',hp,QMat.e_mul,add_neg_cancel,map_zero]
  have hs := (spaceForm.area_shear x y q).trans h
  have hb := area_axis_bound ht hs hy
  change spaceForm.area ((a t) x) ((a t) (y + datum.R q x)) ≤ _ at hb
  rwa [datum.add_apply,datum.comm,spaceForm.area_shear] at hb

theorem chamber_lower {t : Coord 2} (ht : Sorted t) (k : K) :
    exp (-(5*t 0+t 1)) ≤ weight (a t * k.val) := by
  have he : firstSq (a t * k.val) ≤ (exp (t 0))^2 := by
    rw [firstSq,act_mul]
    have hh := bound_axis ht (act k.val E)
    rwa [dot_compact,show dot E E = 1 from dot_E,mul_one] at hh
  have hv : √(areaSq (a t * k.val)) ≤ exp (t 0 + t 1) :=
    sqrt_le_iff.mpr ⟨(exp_pos _).le,area_bound ht k⟩
  have hi := mul_le_mul (pow_le_pow_left₀ (first_positive _).le he 2) hv
    (sqrt_nonneg _) (by positivity)
  have he' : (exp (t 0)^2)^2 * exp (t 0+t 1) = exp (5*t 0+t 1) := by
    rw [pow_two,pow_two,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  rw [he'] at hi
  rw [exp_neg,weight,inv_eq_one_div,inv_eq_one_div]
  exact one_div_le_one_div_of_le (mul_pos (pow_pos (first_positive _) 2)
    (sqrt_pos_of_pos (area_positive _))) hi

end BMSZ.Analysis.Principal.Model.QFour
