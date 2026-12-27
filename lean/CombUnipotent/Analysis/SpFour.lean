import CombUnipotent.Analysis.QuaternionFourPlane

/-! # The quaternionic hyperbolic space of signature (2,2) -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt
open Witt.Hermitian (ii ii_square)
open QFour (spaceForm)
open QMat (Column)

abbrev Space := QFour.Space
abbrev right := QFour.right
abbrev right₂ := QFour.right₂
abbrev dot := QFour.dot
abbrev form := QFour.form

def J₂ (x : Column) : Column := (x.2,x.1)
def J (x : Space) : Space := (J₂ x.1,J₂ x.2)

def Jmap : Space →ₗ[ℝ] Space where
  toFun := J
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem JJ (x : Space) : J (J x) = x := rfl
theorem J_right (q : Quat) (x : Space) : J (right q x) = right q (J x) := rfl

theorem J_iso (x y : Space) : dot (J x) (J y) = dot x y := by
  simp only [J,J₂,dot,QFour.dot,QMat.dot]
  ring

theorem J_form (x y : Space) : form (J x) (J y) = form x y := by
  simp only [J,J₂,form,QFour.form,QFour.pair]
  abel

theorem right_sq (x : Space) : right ii (right ii x) = -x := by
  change QFour.datum.R ii (QFour.datum.R ii x) = _
  rw [spaceForm.R_mul,ii_square,spaceForm.R_neg,spaceForm.R_e]

theorem right_iso (x y : Space) : dot (right ii x) (right ii y) = dot x y := by
  change QFour.datum.dot (QFour.datum.R ii x) (QFour.datum.R ii y) = QFour.datum.dot x y
  rw [← spaceForm.re,← spaceForm.re,spaceForm.left,spaceForm.right]
  generalize spaceForm.h x y = z
  simp [ii,adj,mul]

/-- Twisting the Hermitian involution by right multiplication by i
gives a real skew operator. The two group conditions are equivalent
because all right multipliers already commute with every element. -/
def datum : Datum Space where
  dot := QFour.datum.dot
  symm := QFour.datum.symm
  pos := QFour.datum.pos
  J := (QFour.datum.R ii).comp Jmap
  sq x := by
    change right ii (J (right ii (J x))) = _
    rw [J_right,JJ,right_sq]
  iso x y := (right_iso (J x) (J y)).trans (J_iso x y)
  R := QFour.datum.R

theorem good_iff (p : Datum.End Space × Datum.End Space) :
    datum.Good p ↔
    (∀ x, p.2 (p.1 x) = x) ∧ (∀ x, p.1 (p.2 x) = x) ∧
    (∀ x y, dot (p.1 x) (J (p.1 y)) = dot x (J y)) ∧
    (∀ q x, p.1 (right q x) = right q (p.1 x)) := by
  constructor
  · intro h
    refine ⟨h.left,h.right,?_,h.comm⟩
    intro x y
    have he := h.skew x (datum.R ii y)
    rw [h.comm] at he
    change QFour.datum.dot (p.1 x) (right ii (J (right ii (p.1 y)))) =
      QFour.datum.dot x (right ii (J (right ii y))) at he
    rw [J_right,J_right,right_sq,right_sq,map_neg,map_neg,neg_inj] at he
    exact he
  · rintro ⟨hl,hr,h,hq⟩
    refine ⟨hl,hr,?_,hq⟩
    intro x y
    have he := h x (right ii y)
    rw [hq,J_right,J_right] at he
    exact he

abbrev G := datum.G
abbrev K := datum.K

def act (g : G) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.ofContinuousLinearMap g.val.1 g.val.2
    (ContinuousLinearMap.ext g.property.right) (ContinuousLinearMap.ext g.property.left)

theorem act_one (x : Space) : act 1 x = x := rfl
theorem act_mul (g h : G) (x : Space) : act (g*h) x = act g (act h x) := rfl
theorem act_inv (g : G) : act g⁻¹ = (act g).symm := ContinuousLinearEquiv.ext rfl

theorem act_cont : Continuous (fun p : G × Space ↦ act p.1 p.2) := datum.g_cont

theorem act_right (g : G) (q : Quat) (x : Space) :
    act g (right q x) = right q (act g x) := datum.comm g q x

theorem preserves (g : G) (x y : Space) :
    dot (act g x) (J (act g y)) = dot x (J y) := ((good_iff _).mp g.property).2.2.1 _ _

theorem dot_compact (k : K) (x y : Space) :
    dot (act k.val x) (act k.val y) = dot x y := (datum.mem_K _).mp k.property x y

theorem act_ext {g h : G} (e : ∀ x, act g x = act h x) : g = h := datum.ext e

theorem form_act (g : G) (x y : Space) : form (act g x) (J (act g y)) = form x (J y) := by
  apply Hermitian.test
  intro q
  change (mul (spaceForm.h _ _) q).1.re = (mul (spaceForm.h _ _) q).1.re
  rw [← spaceForm.right,← spaceForm.right,spaceForm.re,spaceForm.re]
  exact (show dot (act g x) (right q (J (act g y))) = dot x (right q (J y)) by
    rw [← J_right,← J_right,← act_right,preserves])

end BMSZ.Analysis.Principal.Model.SpFour
