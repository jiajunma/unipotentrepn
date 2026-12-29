import CombUnipotent.Orbit.Eigenflag.OperatorValue
import CombUnipotent.Orbit.Eigenflag.LinearModel
import CombUnipotent.Orbit.Eigenflag.LieCoordinates

/-! # First variations of the coordinates in the graph chart -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

/-- Matrix displacement, scalar and graph coordinate. -/
abbrev ChartSpace (C : ClassicalSpace V) (P : Submodule ℂ V) :=
  C.g × ℂ × (P →ₗ[ℂ] V ⧸ P)

/-- Project the matrix and retain the parameter. -/
def chart_projection (P : Submodule ℂ V)
    (q : C.g →ₗ[ℂ] orbit_directions C T) :
    ChartSpace C P →ₗ[ℂ] orbit_directions C T × ℂ :=
  (q ∘ₗ LinearMap.fst ℂ _ _).prod
    (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

variable {σ : Type*} [Finite σ] (e : ChartSpace C P ≃ₗ[ℂ] (σ → ℂ))
  {a : σ → TrivSqZeroExt ℂ ℂ} (ha : ∀ i, (a i).fst = 0)

include ha

omit [FiniteDimensional ℂ V] in
theorem chart_matrix (T : Module.End ℂ V) :
    vector_value e a (fun z ↦ T + z.1.val) (affine_direction e a).1.val := by
  have h := vector_value.linear e ha (C.g.subtype ∘ₗ LinearMap.fst ℂ _ _)
  have hx := (vector_value.const e a T).add h
  rw [zero_add] at hx
  exact hx

omit [FiniteDimensional ℂ V] in
theorem chart_scalar : vector_value e a (fun z ↦ z.2.1) (affine_direction e a).2.1 :=
  vector_value.linear e ha (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

omit [FiniteDimensional ℂ V] in
theorem chart_graph : vector_value e a (fun z ↦ z.2.2) (affine_direction e a).2.2 :=
  vector_value.linear e ha (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

omit [FiniteDimensional ℂ V] in
theorem chart_lift (h : quotient_section P r) (x : V) :
    vector_value e a (fun z ↦ (1 + graph_lift h z.2.2) x)
      (graph_lift h (affine_direction e a).2.2 x) := by
  have hc := (vector_value.const e a (1 : Module.End ℂ V)).add
    ((chart_graph e ha).map (graph_lift h))
  rw [zero_add] at hc
  exact hc.map (LinearMap.applyₗ x)

end BMSZ.Orbit.Eigenflag
