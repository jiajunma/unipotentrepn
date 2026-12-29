import CombUnipotent.Orbit.Eigenflag.GraphCentre
import CombUnipotent.Orbit.Eigenflag.PluckerPolynomial

/-! # Polynomial coordinates of the graph and the base projection -/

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

omit [FiniteDimensional ℂ V] in
/-- The graph frame is affine in the ambient graph coordinates. -/
theorem graph_frame_value [Finite ι] (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ))
    (h : quotient_section P r) (v : Fin k → V) (j : Fin k) :
    ∃ a, vector_value e 0 (fun y ↦ graph_frame h v y.2.2 j) a := by
  let D : ChartSpace C P →ₗ[ℂ] V :=
    LinearMap.applyₗ (v j) ∘ₗ graph_lift h ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _
  exact ⟨_,(vector_value.const e 0 (v j)).add (vector_value.linear e (fun _ ↦ rfl) D)⟩

/-- Polynomial coordinates of the Plücker tensor as functions on
the entire affine space of graphs with matrix and scalar variables. -/
theorem graph_tensor_polynomial [Finite ι] (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ))
    (h : quotient_section P r) (v : Fin k → V) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (i : σ) :
    ∃ q : MvPolynomial ι ℂ, ∀ y, aeval (e y) q = d (graph_tensor h v y.2.2) i := by
  choose a ha using graph_frame_value e h v
  exact plucker_polynomial ha (LinearMap.proj i ∘ₗ d.toLinearMap)

omit [FiniteDimensional ℂ V] in
theorem graph_base_polynomial [Finite ι] (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ))
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (i : τ) :
    ∃ q : MvPolynomial ι ℂ, ∀ y, aeval (e y) q = b (graph_base C P y) i := by
  obtain ⟨q,hq,_⟩ := dual_value.linear (a := 0) e (fun _ ↦ rfl)
    (LinearMap.proj i ∘ₗ b.toLinearMap ∘ₗ graph_base C P)
  exact ⟨q,hq⟩

end BMSZ.Orbit.Eigenflag
