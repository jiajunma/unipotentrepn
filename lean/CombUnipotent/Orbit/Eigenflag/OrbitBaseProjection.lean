import CombUnipotent.Orbit.Eigenflag.GraphForward
import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates

/-! # One projection onto the orbit directions for every flag -/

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

/-- The common base projection records the chosen orbit
directions and leaves the line parameter unchanged. -/
def orbit_base_projection {T : Module.End ℂ V} (q : C.g →ₗ[ℂ] orbit_directions C T) :
    (C.g × ℂ) →ₗ[ℂ] Parameters C T :=
  (q ∘ₗ LinearMap.fst ℂ _ _).prod (LinearMap.snd ℂ _ _)

omit [FiniteDimensional ℂ V] in
theorem orbit_base_projection_chart (P : Submodule ℂ V) (q : C.g →ₗ[ℂ] orbit_directions C T)
    (y : ChartSpace C P) :
    orbit_base_projection q (graph_base C P y) = chart_projection P q y := rfl

omit [FiniteDimensional ℂ V] in
theorem orbit_base_projection_exists (C : ClassicalSpace V) (T : Module.End ℂ V) (ht : T ∈ C.g) :
    ∃ q : C.g →ₗ[ℂ] orbit_directions C T,
      ∀ a : orbit_directions C T, q ⟨a,directions_le ht a.prop⟩ = a := by
  obtain ⟨p,hp⟩ := projection_exists C T
  exact ⟨p ∘ₗ C.g.subtype,hp⟩

end BMSZ.Orbit.Eigenflag
