import CombUnipotent.Orbit.Eigenflag.CompletedIncidence

/-! # The scalar and orbit coordinates as separate variables -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {σ τ : Type*} [Finite σ] [Finite τ]
  {e : ChartSpace C P ≃ₗ[ℂ] (σ → ℂ)} {v : Parameters C T ≃ₗ[ℂ] (τ → ℂ)}
  {q : C.g →ₗ[ℂ] orbit_directions C T} {W : τ → MvPolynomial σ ℂ}

/-- Keep the scalar as a distinguished variable, indexed by
none. The remaining coordinates come from the orbit directions. -/
def parameter_coordinates (u : orbit_directions C T ≃ₗ[ℂ] (τ → ℂ)) :
    Parameters C T ≃ₗ[ℂ] (Option τ → ℂ) where
  toFun y i := i.elim y.2 (u y.1)
  invFun f := (u.symm (fun j ↦ f (some j)),f none)
  left_inv y := Prod.ext (u.symm_apply_apply y.1) rfl
  right_inv f := by
    funext i
    cases i with
    | none => rfl
    | some i => exact congrFun (u.apply_symm_apply (fun j ↦ f (some j))) i
  map_add' x y := by
    funext i
    cases i with
    | none => rfl
    | some i => exact congrFun (map_add u x.1 y.1) i
  map_smul' c x := by
    funext i
    cases i with
    | none => rfl
    | some i => exact congrFun (map_smul u c x.1) i

omit [FiniteDimensional ℂ V] [Finite σ] [Finite τ] in
theorem scalar_coordinate (u : orbit_directions C T ≃ₗ[ℂ] (τ → ℂ))
    {W : Option τ → MvPolynomial σ ℂ}
    (hw : linear_model e (parameter_coordinates u) (chart_projection P q) W)
    (z : ChartSpace C P) : MvPolynomial.aeval (e z) (W none) = z.2.1 := hw none z

omit [FiniteDimensional ℂ V] [Finite σ] [Finite τ] in
theorem orbit_coordinate (u : orbit_directions C T ≃ₗ[ℂ] (τ → ℂ))
    {W : Option τ → MvPolynomial σ ℂ}
    (hw : linear_model e (parameter_coordinates u) (chart_projection P q) W)
    (j : τ) (z : ChartSpace C P) :
    MvPolynomial.aeval (e z) (W (some j)) = u (q z.1) j := hw (some j) z

end BMSZ.Orbit.Eigenflag
