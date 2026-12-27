import CombUnipotent.Analysis.QuaternionFourHermitian
import CombUnipotent.Analysis.PrincipalWittSpace
import CombUnipotent.Analysis.PrincipalWittAdjoint

/-! # The four-dimensional quaternionic skew space in paired Witt coordinates -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open Witt
open scoped InnerProductSpace

abbrev Space := QMat.Column × QMat.Column

def J₂ (x : QMat.Column) : QMat.Column := (x.2,-x.1)

def J (x : Space) : Space := (J₂ x.1,J₂ x.2)

def dot (x y : Space) : ℝ := QMat.dot x.1 y.1 + QMat.dot x.2 y.2

def right₂ (q : Quat) (x : QMat.Column) : QMat.Column :=
  (QMat.pack.symm (mul (QMat.pack x.1) q),QMat.pack.symm (mul (QMat.pack x.2) q))

def right (q : Quat) (x : Space) : Space := (right₂ q x.1,right₂ q x.2)

theorem positive (x : Space) (hx : x ≠ 0) : 0 < dot x x := by
  simp only [dot,QMat.dot,real_inner_self_eq_norm_sq]
  by_contra! hn
  have h₁ : x.1.1 = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖x.1.2‖,sq_nonneg ‖x.2.1‖,sq_nonneg ‖x.2.2‖])
  have h₂ : x.1.2 = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖x.1.1‖,sq_nonneg ‖x.2.1‖,sq_nonneg ‖x.2.2‖])
  have h₃ : x.2.1 = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖x.1.1‖,sq_nonneg ‖x.1.2‖,sq_nonneg ‖x.2.2‖])
  have h₄ : x.2.2 = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖x.1.1‖,sq_nonneg ‖x.1.2‖,sq_nonneg ‖x.2.1‖])
  exact hx (Prod.ext (Prod.ext h₁ h₂) (Prod.ext h₃ h₄))

def datum : Datum Space where
  dot := LinearMap.mk₂ ℝ dot
    (by intros; simp [dot,QMat.dot,inner_add_left]; ring)
    (by intros; simp [dot,QMat.dot,real_inner_smul_left]; ring)
    (by intros; simp [dot,QMat.dot,inner_add_right]; ring)
    (by intros; simp [dot,QMat.dot,real_inner_smul_right]; ring)
  symm x y := by simp only [LinearMap.mk₂_apply,dot,QMat.dot_comm x.1,QMat.dot_comm x.2]
  pos := positive
  J := {
    toFun := J
    map_add' := by intros; simp [J,J₂,add_comm]
    map_smul' := by intros; simp [J,J₂]
  }
  sq x := by change J (J x) = -x; simp [J,J₂]; rfl
  iso x y := by change dot (J x) (J y) = dot x y; simp [J,J₂,dot,QMat.dot]; ring
  R q := {
    toFun := right q
    map_add' := by intros; simp [right,right₂,mul_add_left]
    map_smul' := by intros; simp [right,right₂,mul_smul_left]
  }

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
    dot (act g x) (J (act g y)) = dot x (J y) := datum.skew g x y

theorem dot_compact (k : K) (x y : Space) :
    dot (act k.val x) (act k.val y) = dot x y := (datum.mem_K _).mp k.property x y

theorem act_ext {g h : G} (e : ∀ x, act g x = act h x) : g = h := datum.ext e

end BMSZ.Analysis.Principal.Model.QFour
