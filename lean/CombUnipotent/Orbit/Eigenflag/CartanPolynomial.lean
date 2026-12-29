import CombUnipotent.Orbit.Eigenflag.CartanImage
import CombUnipotent.Orbit.Eigenflag.ImageCompletion
import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # The polynomial involution preserves both defining ideals -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

open MvPolynomial

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

/-- Pullback by the scalar-preserving involution, in any
centred linear coordinates on the ambient space. -/
def cartan_polynomial (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) :
    MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
  aeval (linear_model_exists b b (cartan_base C)).choose

omit [FiniteDimensional ℂ V] in
theorem cartan_polynomial_eval (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (y : C.g × ℂ) (f : MvPolynomial τ ℂ) :
    aeval (b y) (cartan_polynomial b f) = aeval (b (cartan_base C y)) f := by
  rw [cartan_polynomial,comp_aeval_apply]
  congr 2
  exact _root_.funext fun i ↦ (linear_model_exists b b (cartan_base C)).choose_spec i y

omit [FiniteDimensional ℂ V] in
theorem cartan_polynomial_sq (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (f : MvPolynomial τ ℂ) :
    cartan_polynomial b (cartan_polynomial b f) = f := by
  apply polynomial_ext b
  intro y
  rw [cartan_polynomial_eval,cartan_polynomial_eval,cartan_base_sq]

omit [FiniteDimensional ℂ V] in
theorem cartan_polynomial_scalar {t : MvPolynomial τ ℂ}
    (ht : ∀ y, aeval (b y) t = y.2) : cartan_polynomial b t = t := by
  apply polynomial_ext b
  intro y
  rw [cartan_polynomial_eval,ht,ht]
  rfl

omit [FiniteDimensional ℂ V] in
theorem cartan_polynomial_point {f : MvPolynomial τ ℂ}
    (hf : f ∈ idealOfVars τ ℂ) : cartan_polynomial b f ∈ idealOfVars τ ℂ := by
  rw [variables_test] at hf ⊢
  have hz : (fun _ : τ ↦ (0 : ℂ)) = b 0 := (_root_.map_zero b).symm
  rw [hz,cartan_polynomial_eval,_root_.map_zero,← hz]
  exact hf

theorem cartan_polynomial_image (ht : T ∈ C.p) {f : MvPolynomial τ ℂ}
    (hf : f ∈ image_equations T xs k b) :
    cartan_polynomial b f ∈ image_equations T xs k b := by
  rw [mem_image_equations] at hf ⊢
  intro y hy
  rw [cartan_polynomial_eval]
  exact hf _ (cartan_image_preserves ht hy)

end BMSZ.Orbit.Eigenflag
