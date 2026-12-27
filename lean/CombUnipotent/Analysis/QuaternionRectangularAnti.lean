import CombUnipotent.Analysis.QuaternionRectangularPhase

/-! # A skew anti-isometry produces the real symmetry of the target -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Rectangular
open Heisenberg Real Witt
open Witt.Three (datum weyl)
open Witt.Three.Split (V pack pack_dot base base_pack)
open scoped InnerProductSpace

open Witt.Hermitian (jj)

def anti : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun x ↦ (x.1,mul jj x.2.1,-x.2.2)
  invFun := fun x ↦ (x.1,-mul jj x.2.1,-x.2.2)
  left_inv := by intro x; simp [jj,mul]
  right_inv := by intro x; simp [jj,mul]
  map_add' := by intros; simp [mul_add_right,add_comm]
  map_smul' := by intros; simp [mul_smul_right] }

theorem anti_eq (x : Space) : anti x = (x.1,mul jj x.2.1,-x.2.2) := rfl

theorem anti_comm : Quaternionic anti.toLinearEquiv.toLinearMap := by
  intro q x
  change anti (Three.right q x) = Three.right q (anti x)
  simp [anti_eq,Three.right,mul_neg_left,mul_assoc']

theorem anti_J (x : Space) : anti (datum.J x) = -datum.J (anti x) := by
  change anti (Three.complex x) = -Three.complex (anti x)
  simp [anti_eq,Three.complex,jj,mul]

theorem anti_iso (x y : Space) : datum.dot (anti x) (anti y) = datum.dot x y := by
  have h (z) : datum.dot (anti z) (anti z) = datum.dot z z := by
    rw [Three.dot_self,Three.dot_self,anti_eq]
    simp [energy,size_neg,size_mul,show size jj = 1 by simp [size,jj]]
  have e := h (x+y)
  rw [map_add,map_add datum.dot,LinearMap.add_apply,map_add,map_add,h,h,
    map_add datum.dot,LinearMap.add_apply,map_add,map_add,datum.symm (anti y) (anti x),
    datum.symm y x] at e
  linarith

def reflection : Coord 24 ≃L[ℝ] Coord 24 :=
  (pack.symm.trans (anti.prodCongr anti)).trans pack

theorem reflection_pack (x : V) : reflection (pack x) = pack (anti x.1,anti x.2) := by
  simp [reflection]

theorem reflection_iso (x y) : dot (reflection x) (reflection y) = dot x y := by
  obtain ⟨x,rfl⟩ := pack.surjective x
  obtain ⟨y,rfl⟩ := pack.surjective y
  simp only [reflection_pack,pack_dot,anti_iso]

def R : Cotangent 24 := ⟨reflection,reflection,reflection_iso,
  volume_orthogonal _ (fun x ↦ reflection_iso x x)⟩

theorem reflected_point (x : M) (z : ℝ) :
    Implementer.flipP 24 (R.lift.sym (point x z)) = point (onCols anti x) (-z) := by
  change Point.mk (reflection (frame x).1) (-reflection (frame x).2) (-z) = _
  simp only [point,frame_eq,reflection_pack,anti_J,onCols]
  rw [← map_neg]
  simp

theorem reality (g : SpFour.G) (a : Point 24) :
    Implementer.flipP 24 (R.lift.sym ((motion g).point a)) =
      (motion g).point (Implementer.flipP 24 (R.lift.sym a)) := by
  obtain ⟨x,z,rfl⟩ := points a
  rw [motion_point,reflected_point,reflected_point,motion_point]
  exact congrArg (fun y ↦ point y (-z)) (commute _ anti_comm g x)

end BMSZ.Analysis.Principal.Model.Rectangular
