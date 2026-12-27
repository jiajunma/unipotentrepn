import CombUnipotent.Analysis.SymplecticBasis

/-! # Complexification of a real phase change -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}

abbrev CPhase (l : ℕ) := Fin l × Bool → ℂ

def inc : Phase l →ₗ[ℝ] CPhase l where
  toFun x p := (x p : ℂ)
  map_add' x y := by ext p; simp
  map_smul' a x := by ext p; simp

def realPart : CPhase l →ₗ[ℝ] Phase l where
  toFun x := WithLp.toLp 2 fun p ↦ (x p).re
  map_add' x y := by ext p; simp
  map_smul' a x := by ext p; simp

def imaginary : CPhase l →ₗ[ℝ] Phase l where
  toFun x := WithLp.toLp 2 fun p ↦ (x p).im
  map_add' x y := by ext p; simp
  map_smul' a x := by ext p; simp

@[simp] theorem inc_apply (x : Phase l) (p : Fin l × Bool) : inc x p = ↑(x p) := rfl
@[simp] theorem realPart_apply (x : CPhase l) (p) : realPart x p = (x p).re := rfl
@[simp] theorem imaginary_apply (x : CPhase l) (p) : imaginary x p = (x p).im := rfl
@[simp] theorem realPart_inc (x : Phase l) : realPart (inc x) = x := by ext; simp
@[simp] theorem imaginary_inc (x : Phase l) : imaginary (inc x) = 0 := by ext; simp

theorem split (x : CPhase l) : inc (realPart x) + Complex.I • inc (imaginary x) = x := by
  funext p
  simpa [mul_comm] using Complex.re_add_im (x p)

theorem real_smul (c : ℂ) (x : CPhase l) :
    realPart (c • x) = c.re • realPart x - c.im • imaginary x := by
  ext p
  simp

theorem imag_smul (c : ℂ) (x : CPhase l) :
    imaginary (c • x) = c.re • imaginary x + c.im • realPart x := by
  ext p
  simp

def extend (A : Module.End ℝ (Phase l)) : Module.End ℂ (CPhase l) where
  toFun x := inc (A (realPart x)) + Complex.I • inc (A (imaginary x))
  map_add' x y := by simp only [map_add,smul_add]; abel
  map_smul' a x := by
    simp only [real_smul,imag_smul,map_sub,map_add,map_smul,RingHom.id_apply]
    funext p
    apply Complex.ext <;> simp [Complex.real_smul]

@[simp] theorem extend_inc (A : Module.End ℝ (Phase l)) (x : Phase l) :
    extend A (inc x) = inc (A x) := by simp [extend]

theorem ext_of_real {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : CPhase l →ₗ[ℂ] V) (h : ∀ x, A (inc x) = B (inc x)) (x : CPhase l) :
    A x = B x := by
  rw [← split x,map_add,map_add,map_smul,map_smul,h,h]

def extendEquiv (U : Phase l ≃ₗᵢ[ℝ] Phase l) : CPhase l ≃ₗ[ℂ] CPhase l where
  __ := extend U.toLinearEquiv.toLinearMap
  invFun := extend U.symm.toLinearEquiv.toLinearMap
  left_inv := ext_of_real ((extend U.symm.toLinearEquiv.toLinearMap).comp
    (extend U.toLinearEquiv.toLinearMap)) LinearMap.id (by intro x; simp)
  right_inv := ext_of_real ((extend U.toLinearEquiv.toLinearMap).comp
    (extend U.symm.toLinearEquiv.toLinearMap)) LinearMap.id (by intro x; simp)

@[simp] theorem extendEquiv_inc (U : Phase l ≃ₗᵢ[ℝ] Phase l) (x : Phase l) :
    extendEquiv U (inc x) = inc (U x) := extend_inc U.toLinearEquiv.toLinearMap x

theorem inc_injective : Function.Injective (inc (l := l)) :=
  Function.LeftInverse.injective realPart_inc

theorem inc_smul (c : ℝ) (x : Phase l) : inc (c • x) = (c : ℂ) • inc x := by
  funext p
  simp

end BMSZ.Analysis.Symplectic
