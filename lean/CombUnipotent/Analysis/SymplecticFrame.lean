import CombUnipotent.Analysis.SymplecticComplex
import CombUnipotent.Analysis.BalancedVacuumPolar

/-!
# The action on a real orthonormal symplectic frame

In phase coordinates the map J of a classical space is conjugation, and
minus L is the quarter turn. The Cartan factor acts by an ordinary real
symmetric operator and the compact factor by a complex-linear isometry.
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

/-- A complexified real frame. Its vectors are the columns of e. -/
structure Adapted (C : ClassicalSpace V) (l : ℕ) where
  e : CPhase l ≃ₗ[ℂ] V
  real : ∀ x, C.J (e (inc x)) = e (inc x)
  quarter : ∀ x, e (inc (turn l x)) = -C.L (e (inc x))
  metric : ∀ x y, ⟪x,y⟫_ℝ = (C.h (e (inc x)) (e (inc y))).re

namespace Adapted

variable (D : Adapted C l)

def vec (x : Phase l) := D.e (inc x)

theorem injective : Function.Injective D.vec := D.e.injective.comp inc_injective

theorem fixed (x : Phase l) : C.J (D.vec x) = D.vec x := D.real x

theorem conj (x : CPhase l) : C.J (D.e x) = D.e (star x) := by
  have hs : D.e x = D.e (inc (realPart x)) + Complex.I • D.e (inc (imaginary x)) := by
    rw [← map_smul,← map_add,split]
  have hc : star x = inc (realPart x) - Complex.I • inc (imaginary x) := by
    funext p
    apply Complex.ext <;> simp
  rw [hs,map_add,map_smulₛₗ,D.real,D.real,hc,map_sub,map_smul]
  simp [sub_eq_add_neg]

theorem recover {v : V} (h : C.J v = v) :
    D.vec (realPart (D.e.symm v)) = v := by
  obtain ⟨x,rfl⟩ := D.e.surjective v
  rw [D.conj] at h
  have hs := D.e.injective h
  have hi (p) : (x p).im = 0 := by
    have h₁ := congrArg Complex.im (congrFun hs p)
    simp at h₁
    linarith
  rw [vec,D.e.symm_apply_apply]
  apply congrArg D.e
  funext p
  apply Complex.ext <;> simp [hi]

def act (g : C.realGroup) : Module.End ℝ (Phase l) :=
  realPart.comp <| ((D.e.symm.toLinearMap.comp (g.val.toLinearMap.comp D.e.toLinearMap)).restrictScalars ℝ).comp inc

theorem act_vec (g : C.realGroup) (x : Phase l) :
    D.vec (D.act g x) = g.val (D.vec x) :=
  D.recover (v := g.val (D.vec x)) (by rw [g.property.2,D.fixed])

theorem act_mul (g h : C.realGroup) (x : Phase l) :
    D.act (g*h) x = D.act g (D.act h x) := by
  apply D.injective
  rw [D.act_vec,D.act_vec,D.act_vec]
  rfl

theorem vec_turn (x : Phase l) : D.vec (turn l x) = -C.L (D.vec x) := D.quarter x

theorem vec_smul (c : ℝ) (x : Phase l) : D.vec (c • x) = (c : ℂ) • D.vec x := by
  rw [vec,inc_smul,map_smul,vec]

theorem inner (x y : Phase l) : ⟪x,y⟫_ℝ = (C.h (D.vec x) (D.vec y)).re := D.metric x y

end Adapted
end BMSZ.Analysis.Symplectic
