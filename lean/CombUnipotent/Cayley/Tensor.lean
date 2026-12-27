import CombUnipotent.Cayley.RowFactors
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Equation (9.6) as the canonical evaluation isomorphism -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ} {l : ℕ} {t : Normal C}

open scoped TensorProduct

/-- The finite direct sum for an exponent l annihilating the raising operator. -/
abbrev Total (t : Normal C) (l : ℕ) :=
  (i : Fin l) → Mult t i.val ⊗[ℂ] Std i.val

def coordinates (V : Type*) [AddCommGroup V] [Module ℂ V] (n : ℕ) :
    (V ⊗[ℂ] Std n) ≃ₗ[ℂ] (Fin (n+1) → V) :=
  (TensorProduct.piRight ℂ ℂ V (fun _ : Fin (n+1) ↦ ℂ)).trans
    (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.rid ℂ V)

theorem coordinates_tmul (x : V) (u : Std n) : coordinates V n (x ⊗ₜ[ℂ] u) = pure n x u := rfl

namespace Model
variable (P : Model t l)

def contract (i : Fin l) : (Mult t i.val ⊗[ℂ] Std i.val) ≃ₗ[ℂ] P.A.row i :=
  (TensorProduct.congr (P.identify i).symm (LinearEquiv.refl ℂ _)).trans
    (coordinates _ i.val)

def evaluation : Total t l ≃ₗ[ℂ] V :=
  (LinearEquiv.piCongrRight P.contract).trans P.e

theorem evaluation_tmul (i : Fin l) (f : Mult t i.val) (u : Std i.val) :
    P.evaluation (Pi.single i (f ⊗ₜ[ℂ] u)) = f.val u := by
  obtain ⟨x,rfl⟩ := (P.identify i).surjective f
  rw [P.evaluate,evaluation,LinearEquiv.trans_apply]
  apply congrArg P.e
  funext j
  rw [LinearEquiv.piCongrRight_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,contract,LinearEquiv.trans_apply,
      TensorProduct.congr_tmul,LinearEquiv.symm_apply_apply]
    exact coordinates_tmul x u
  rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

end Model

/-- The value on pure tensors determines a map out of the finite sum. -/
theorem ext_evaluation {W : Type*} [AddCommGroup W] [Module ℂ W]
    {p q : Total t l →ₗ[ℂ] W} (h : ∀ i : Fin l, ∀ f : Mult t i.val, ∀ u : Std i.val,
      p (Pi.single i (f ⊗ₜ[ℂ] u)) = q (Pi.single i (f ⊗ₜ[ℂ] u))) : p = q := by
  apply LinearMap.pi_ext
  intro i z
  induction z using TensorProduct.inductionOn with
  | tmul f u => exact h i f u
  | add x y hx hy => rw [Pi.single_add,map_add,map_add,hx,hy]

/-- The evaluation isomorphism is independent of all choices of splitting. -/
theorem evaluation_unique (P : Model t l) (p : Total t l ≃ₗ[ℂ] V)
    (h : ∀ i : Fin l, ∀ f : Mult t i.val, ∀ u : Std i.val,
      p (Pi.single i (f ⊗ₜ[ℂ] u)) = f.val u) : p = P.evaluation :=
  LinearEquiv.toLinearMap_injective (ext_evaluation fun i f u ↦
    (h i f u).trans (P.evaluation_tmul i f u).symm)

theorem equation_9_6 [FiniteDimensional ℂ V] {s : Analysis.Kind} (hs : RowType C s 0)
    (h : t.E^l = 0) : ∃! p : Total t l ≃ₗ[ℂ] V,
      ∀ i : Fin l, ∀ f : Mult t i.val, ∀ u : Std i.val,
        p (Pi.single i (f ⊗ₜ[ℂ] u)) = f.val u := by
  obtain ⟨P⟩ := model_exists hs h
  exact ⟨P.evaluation,P.evaluation_tmul,evaluation_unique P⟩

end St

end BMSZ.Cayley
