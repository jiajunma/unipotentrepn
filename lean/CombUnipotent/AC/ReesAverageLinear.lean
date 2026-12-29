import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Linearity of a weakly defined average
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {G X : Type} [AddCommGroup X] [Module ℂ X]

theorem average_linear {Y : Type} [AddCommGroup Y] [Module ℂ Y] (R : Dual ℂ (G → ℂ))
    (d : G → X →ₗ[ℂ] Y)
    (h : ∀ x, ∃ y : Y, ∀ l : Dual ℂ Y, l y = R (fun g ↦ l (d g x))) :
  ∃ A : X →ₗ[ℂ] Y, ∀ x, ∀ l : Dual ℂ Y, l (A x) = R (fun g ↦ l (d g x)) := by
  choose y hy using h
  have ext {u v : Y} (hu : ∀ l : Dual ℂ Y, l u = l v) : u = v := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    exact fun l ↦ by rw [map_sub, hu, sub_self]
  refine ⟨{ toFun := y, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x₁ x₂
    apply ext
    intro l
    calc
      l (y (x₁ + x₂)) = R (fun g ↦ l (d g (x₁ + x₂))) := hy (x₁ + x₂) l
      _ = R (fun g ↦ l (d g x₁)) + R (fun g ↦ l (d g x₂)) := by
        rw [← map_add]
        apply congrArg R
        funext g
        simp [Pi.add_apply]
      _ = l (y x₁) + l (y x₂) := by rw [← hy x₁ l, ← hy x₂ l]
      _ = l (y x₁ + y x₂) := (map_add l _ _).symm
  · intro c x
    apply ext
    intro l
    simp only [RingHom.id_apply]
    calc
      l (y (c • x)) = R (fun g ↦ l (d g (c • x))) := hy (c • x) l
      _ = R (c • (fun g ↦ l (d g x))) := by
        apply congrArg R
        funext g
        simp [Pi.smul_apply]
      _ = c • R (fun g ↦ l (d g x)) := map_smul R c _
      _ = c • l (y x) := by rw [← hy x l]
      _ = l (c • y x) := (map_smul l c _).symm
  · intro x l
    exact hy x l

end BMSZ.AC.Rees
