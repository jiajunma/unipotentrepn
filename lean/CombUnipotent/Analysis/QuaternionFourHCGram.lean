import CombUnipotent.Analysis.QuaternionFourHCGeometry

/-! # Exact single-wall Gram determinant for O*(8) -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open Witt Real WallHC
open QMat (pack)

theorem mixed_re (x y : Quat) : (mul x y).1.re = (mul y x).1.re := by
  simp [mul]
  ring

theorem size_add (x y : Quat) :
    size (x+y) = size x + size y + 2 * (mul (adj x) y).1.re := by
  simp only [size,QMat.norm_formula,Prod.fst_add,Prod.snd_add,Complex.add_re,Complex.add_im]
  simp [mul,adj]
  ring

theorem mixed_size (u v : ℝ) (x y : Quat) :
    size (u • x + v • y) = u^2 * size x + v^2 * size y +
      2*u*v*(mul (adj x) y).1.re := by
  rw [size_add,size_smul,size_smul,adj_smul,mul_smul_left,mul_smul_right]
  simp [Complex.real_smul]
  ring

def mixed (x : Space) : ℝ :=
  (mul (adj (mul (pack x.1.1) (adj (pack x.2.1))))
    (mul (pack x.1.2) (adj (pack x.2.2)))).1.re

theorem cross_expand (x : Space) : size (cross x) =
    size (pack x.1.1)*size (pack x.1.2) + size (pack x.2.1)*size (pack x.2.2) + 2*mixed x := by
  rw [cross,size_add,size_mul,size_mul,size_adj,size_adj,mixed,adj_mul,adj_mul,
    QMat.adj_adj,QMat.adj_adj]
  congr 2
  simp [mul,adj]
  ring

def firstSq (g : G) := dot (act g E) (act g E)
def secondSq (g : G) := dot (act g U) (act g U)
def areaSq (g : G) := firstSq g * secondSq g - size (form (act g E) (act g U))

theorem first_wall (t : ℝ) (k : K) :
    firstSq (wall t * k.val) = 1 +
      (exp (2*t)-1)*size (pack (compactRow k).1.1) +
      (exp (-2*t)-1)*size (pack (compactRow k).1.2) := by
  have hh (q : Quat) : size (-q) = size q := by simp [size]
  rw [firstSq,act_mul,wall_length,row_one,row_two,form_E,form_E,hh,size_adj,size_adj,dot_compact]
  exact congrArg (fun d ↦ d + _ + _) dot_E

theorem second_wall (t : ℝ) (k : K) :
    secondSq (wall t * k.val) = 1 +
      (exp (2*t)-1)*size (pack (compactRow k).2.1) +
      (exp (-2*t)-1)*size (pack (compactRow k).2.2) := by
  have hh (q : Quat) : size (-q) = size q := by simp [size]
  have hu : dot U U = 1 := by
    change QMat.dot 0 0 + QMat.dot fstVec fstVec = 1
    rw [add_comm]
    exact dot_E
  rw [secondSq,act_mul,wall_length,row_one,row_two,form_U,form_U,hh,size_adj,size_adj,dot_compact,hu]
  rfl

theorem cross_wall (t : ℝ) (k : K) :
    size (form (act (wall t * k.val) E) (act (wall t * k.val) U)) =
      (exp (2*t)-1)^2 * size (pack (compactRow k).1.1) * size (pack (compactRow k).2.1) +
      (exp (-2*t)-1)^2 * size (pack (compactRow k).1.2) * size (pack (compactRow k).2.2) +
      2*(exp (2*t)-1)*(exp (-2*t)-1)*mixed (compactRow k) := by
  have hh (u v : Quat) : mul (adj (-adj u)) (-adj v) = mul u (adj v) := by
    simp [mul,adj]
  have h : form (act k.val E) (act k.val U) = 0 :=
    (spaceForm.compact k E U).trans ((form_E U).trans (map_zero _))
  rw [act_mul,act_mul,wall_form,h,zero_add,row_one,row_one,row_two,row_two,
    form_E,form_E,form_U,form_U,hh,QMat.adj_adj,mixed_size,size_mul,size_adj,size_mul,size_adj]
  simp only [mul_assoc]
  rfl

theorem flag (k : K) :
    ∃ F : Flag, F.p₀ = size (pack (compactRow k).1.1) ∧
      F.p₁ = size (pack (compactRow k).2.1) ∧ F.m₀ = size (pack (compactRow k).1.2) ∧
      F.m₁ = size (pack (compactRow k).2.2) ∧ F.cross = mixed (compactRow k) ∧
      F.r = 2 * |(cross (compactRow k)).1.re| := by
  let x := compactRow k
  let a := size (pack x.1.1)
  let b := size (pack x.1.2)
  let c := size (pack x.2.1)
  let d := size (pack x.2.2)
  have ha : 0 ≤ a := size_nonneg _
  have hb : 0 ≤ b := size_nonneg _
  have hc : 0 ≤ c := size_nonneg _
  have hd : 0 ≤ d := size_nonneg _
  have hs : a+b+(c+d) = 1 := by
    simp only [a,b,c,d,pack_size,← energy]
    exact row_unit k
  have he : a = 2*(a+c)*(a/(a+c))/2 := by
    by_cases h : a+c = 0
    · rw [h,div_zero]; linarith
    · field_simp
  have hp : a/(a+c) ≤ 1 := by
    by_cases h : a+c = 0
    · rw [h,div_zero]; exact zero_le_one
    · exact (div_le_iff₀ (lt_of_le_of_ne (add_nonneg ha hc) (Ne.symm h))).mpr (by linarith)
  have hm : a*b+c*d+2*mixed x = (2*|(cross x).1.re|)^2/4 := by
    change size _ * size _ + size _ * size _ + 2*mixed x = _
    rw [← cross_expand x,cross_size (row_null k)]
    ring
  refine ⟨⟨2*(a+c),2*|(cross x).1.re|,a/(a+c),by positivity,by linarith,
    by positivity,(cross_le x).trans (row_unit k).le,by positivity,hp,a,c,b,d,mixed x,
    by ring,by linarith,he,hm,hb,by linarith⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem wall_gram (t : ℝ) (k : K) :
    ∃ F : Flag, firstSq (wall t * k.val) = F.lengthSq t ∧
      areaSq (wall t * k.val) = F.volumeSq t ∧ F.p₀ = size (pack (compactRow k).1.1) ∧
      F.r = 2 * |(cross (compactRow k)).1.re| := by
  obtain ⟨F,h₁,h₂,h₃,h₄,h₅,h₆⟩ := flag k
  have h : firstSq (wall t * k.val) = F.lengthSq t := by
    rw [first_wall,Flag.lengthSq,h₁,h₃]
  refine ⟨F,h,?_,h₁,h₆⟩
  rw [areaSq,h,second_wall,cross_wall,Flag.volumeSq,h₁,h₂,h₃,h₄,h₅]

end BMSZ.Analysis.Principal.Model.QFour
