import CombUnipotent.Orbit.Eigenflag.GraphIdeal
import CombUnipotent.Orbit.Eigenflag.EvaluationQuotient

/-! # The actual algebra isomorphism between the two chart rings -/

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

/-- The ring of the normalized incidence is exactly the quotient
used in the graph completion. The displayed evaluation rule fixes
all polynomial classes and in particular the coordinate functions. -/
theorem graph_ring_equiv [Finite σ] [Finite τ] [Finite ι]
    (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)) (h : quotient_section P r)
    (hl : separates_plane P L) (hd : finrank ℂ P = k) (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (hv : Submodule.span ℂ (Set.range v) = P) :
    ∃ u : flag_ring T xs b d L ≃ₐ[ℂ] graph_ring e T xs k h,
      ∀ q, ∃ f : MvPolynomial ι ℂ,
        u (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ f ∧ ∀ y,
          aeval (e y) f =
            cone_eval (aeval (b (graph_base C P y))) (d (graph_tensor h v y.2.2)) q := by
  obtain ⟨F,hF⟩ := graph_substitution b d e h v
  obtain ⟨G,hG⟩ := tensor_substitution b d e L
  let E := graph_slice_equiv T xs b d h hl hd hr ht hv
  obtain ⟨u,hu,_⟩ := evaluation_quotient_equiv
    (a := fun x : flag_slice T xs b d L ↦ cone_eval x.val.1 x.val.2)
    (b := fun y : chart_points C T xs k h ↦ aeval (e y.val))
    (mem_slice_ideal T xs b d L) (mem_graph_ideal e T xs k h)
    E F G (fun y ↦ hF y.val) (fun x ↦ hG x.val.1 x.val.2)
  exact ⟨u,fun q ↦ ⟨F q,hu q,fun y ↦ hF y q⟩⟩

end BMSZ.Orbit.Eigenflag
