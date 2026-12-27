import CombUnipotent.Analysis.SpFourTransitive

/-! # Reading the residual Witt plane from a paired singular direction -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real
open QFour (spaceForm E F fstVec sndVec read read_apply second_expand first_expand mat_ext form_E form_F)
open QMat (Sp Column pack applyM prod starM)

theorem plane_separate (x y : Column) (h : ∀ z, QMat.dot z x = QMat.dot z y) : x = y := by
  apply_fun (fun v : Column ↦ (v,(0:Column))) using fun _ _ e ↦ congrArg Prod.fst e
  apply datum.separate
  intro z
  change dot (x,0) z = dot (y,0) z
  rw [dot,QFour.dot,QFour.dot,QMat.dot_comm x,QMat.dot_comm y,h]

theorem J₂_sq (x : Column) : J₂ (J₂ x) = x := rfl

theorem plane_preserves (M : QMat.Mat) (hs : Function.Surjective (applyM M))
    (h : ∀ x y, QMat.dot (applyM M x) (J₂ (applyM M y)) = QMat.dot x (J₂ y)) :
    QMat.Preserves QMat.Form.symplectic.axis M := by
  have he (y : Column) : applyM (starM M) (J₂ (applyM M y)) = J₂ y :=
    plane_separate _ _ fun x ↦ by rw [← QMat.adjointM,h]
  constructor
  · apply mat_ext
    intro x
    obtain ⟨y,hy⟩ := hs (J₂ x)
    have hx : J₂ (applyM M y) = x := by rw [hy]; rfl
    rw [← hx,QMat.applyM_prod,he,QMat.applyM_prod,← J₂_eq,J₂_sq,
      ← J₂_eq,J₂_sq]
  · apply mat_ext
    intro x
    rw [QMat.applyM_prod,QMat.applyM_prod,← J₂_eq,← J₂_eq,he]

def corner (g : G) := read (act g (0,fstVec)).2 (act g (0,sndVec)).2

theorem second_corner (g : G) (y : Column) : (act g (0,y)).2 = applyM (corner g) y := by
  rw [← second_expand y,map_add,act_right,act_right,corner,read_apply]
  rfl

theorem second_zero {g : G} {t : ℝ}
    (he : act g E = exp t • E) (hf : act g F = exp (-t) • F) (y : Column) :
    (act g (0,y)).1 = 0 := by
  have H (x : Space) : form (act g x) (J (act g (0,y))) = form x (J (0,y)) :=
    form_act g x (0,y)
  have h₁ := H F
  have h₂ := H E
  have hs (x z : Space) (a : ℝ) : form (a • x) z = a • form x z := by
    change spaceForm.h (a • x) z = a • spaceForm.h x z
    rw [spaceForm.flip z,spaceForm.smul,adj_smul,← spaceForm.flip]
  rw [hf,hs,form,form_F,form_F] at h₁
  rw [he,hs,form,form_E,form_E] at h₂
  simp only [J,J₂,Prod.fst_zero,Prod.snd_zero,map_zero,
    smul_eq_zero,(exp_pos _).ne',false_or] at h₁ h₂
  exact Prod.ext (pack.injective (h₁.trans (map_zero _).symm))
    (pack.injective (h₂.trans (map_zero _).symm))

theorem first_axis {g : G} {t : ℝ}
    (he : act g E = exp t • E) (hf : act g F = exp (-t) • F) (x : Column) :
    act g (x,0) = (QMat.act (QMat.sp.a t) x,0) := by
  rw [← first_expand x,map_add,act_right,act_right,he,hf]
  change datum.R (pack x.1) (exp t • E) + datum.R (pack x.2) (exp (-t) • F) =
    (QMat.act ((QMat.matrices .symplectic).plane.a t) x,0)
  rw [map_smul,map_smul,QMat.act_a]
  change exp t • right (pack x.1) E + exp (-t) • right (pack x.2) F = _
  simp [right,QFour.right,E,F,fstVec,sndVec,QFour.right₂,QMat.e_mul,QMat.zero_mul]

theorem split_axis {g : G} {t : ℝ}
    (he : act g E = exp t • E) (hf : act g F = exp (-t) • F) (x y : Column) :
    act g (x,y) = (QMat.act (QMat.sp.a t) x,applyM (corner g) y) := by
  have he' : (x,y) = (x,(0:Column)) + (0,y) := by simp
  rw [he',map_add,first_axis he hf]
  exact Prod.ext (by rw [Prod.fst_add,second_zero he hf,add_zero])
    (by rw [Prod.snd_add,second_corner,zero_add])

theorem remove_axis {g : G} {t : ℝ}
    (he : act g E = exp t • E) (hf : act g F = exp (-t) • F) :
    ∃ h : Sp, g = block (QMat.sp.a t,h) := by
  have hs : Function.Surjective (applyM (corner g)) := by
    intro y
    obtain ⟨⟨u,v⟩,h⟩ := (act g).surjective (0,y)
    rw [split_axis he hf] at h
    exact ⟨v,congrArg Prod.snd h⟩
  have hi (x y : Column) :
      QMat.dot (applyM (corner g) x) (J₂ (applyM (corner g) y)) = QMat.dot x (J₂ y) := by
    have h := preserves g (0,x) (0,y)
    rw [split_axis he hf,split_axis he hf,map_zero] at h
    exact add_left_cancel (a := QMat.dot 0 (J₂ 0)) h
  refine ⟨⟨_,plane_preserves (corner g) hs hi⟩,act_ext fun x ↦ ?_⟩
  exact split_axis he hf x.1 x.2

end BMSZ.Analysis.Principal.Model.SpFour
