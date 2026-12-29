import CombUnipotent.Orbit.Eigenflag.BasedGraphEquiv
import CombUnipotent.Orbit.Eigenflag.LocalizedCompletion
import CombUnipotent.Orbit.Eigenflag.CharacterFibre

/-! # The completed chart at a geometric character -/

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

/-- Transport a local branch at a normalized geometric point to
the completed graph. The formula keeps every ambient polynomial. -/
theorem branch_graph_equiv [Finite σ] [Finite τ] [Finite ι]
    (ht : T ∈ C.g) (hP : admissible C T xs k P)
    (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)) (h : quotient_section P r)
    (hl : separates_plane P L) (hr : ∀ i x, L i (r x) = 0)
    (hp : plane_line P (d.symm z)) (he : d.symm z L = 1)
    {χ : slice_open T xs b d L t →ₐ[ℂ] ℂ}
    (hχ : ∀ f, χ (slice_class T xs b d L t f) = cone_eval (aeval (b 0)) z f) :
    ∃ u : AdicCompletion (RingHom.ker χ.toRingHom) (slice_open T xs b d L t) ≃ₐ[ℂ]
        AdicCompletion (variable_ideal (chart_equations e T xs k h)) (graph_ring e T xs k h),
      ∀ (f : MvPolynomial τ ℂ) (q : MvPolynomial ι ℂ),
        (∀ y, aeval (e y) q = aeval (b (graph_base C P y)) f) →
        u (of _ _ (open_pullback T xs b d L t (projected_class T xs k b t f))) =
          of _ _ (Ideal.Quotient.mk _ q) := by
  let ψ := χ.comp (restrict_slice T xs b d L t)
  obtain ⟨v,hv,hv'⟩ := based_graph_equiv (b := b) (χ := ψ) ht hP e h hl hr hp he hχ
  obtain ⟨u,hu⟩ := localized_completion_equiv (Submonoid.powers (base_to_slice T xs b d L t))
    χ v hv
  refine ⟨u, fun f q hq ↦ ?_⟩
  rw [open_pullback_class, ← hv' f q hq]
  exact hu _

end BMSZ.Orbit.Eigenflag
