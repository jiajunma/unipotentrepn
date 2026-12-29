import CombUnipotent.Orbit.Eigenflag.OrbitBaseProjection

/-! # The scalar and orbit polynomials on the common base -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}


open MvPolynomial

variable {τ σ ι : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)}
  {y : ChartSpace C P}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}


open AdicCompletion

variable {t : MvPolynomial τ ℂ}

variable {δ : Type}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

omit [FiniteDimensional ℂ V] in
/-- The distinguished coordinate can be specified by an arbitrary
polynomial representing the original scalar on the ambient space. -/
theorem base_model_scalar [Finite τ]
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W)
    {s : MvPolynomial τ ℂ} (hs : ∀ a, aeval (b a) s = a.2) : s = W none :=
  polynomial_ext b fun a ↦ (hs a).trans (hw none a).symm

omit [FiniteDimensional ℂ V] in
theorem base_model_orbit [Finite τ]
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W)
    (i : δ) {f : MvPolynomial τ ℂ} (hf : ∀ a, aeval (b a) f = u (q a.1) i) :
    f = W (some i) :=
  polynomial_ext b fun a ↦ (hf a).trans (hw (some i) a).symm

omit [FiniteDimensional ℂ V] in
theorem base_model_zero
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W)
    (i : Option δ) : aeval (b 0) (W i) = 0 := by
  rw [hw, _root_.map_zero, _root_.map_zero]
  rfl

end BMSZ.Orbit.Eigenflag
