import CombUnipotent.Orbit.Eigenflag.GraphSliceEquiv

/-! # The centre and the two original base variables -/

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
theorem graph_forward_base (h : quotient_section P r) (y : ChartSpace C P) :
    base_pair b (graph_forward b d h v y).1 = (y.1,y.2.1) :=
  base_pair_eval b (graph_base C P y)

theorem slice_backward_base (u : (MvPolynomial τ ℂ →ₐ[ℂ] ℂ) × (σ → ℂ)) :
    graph_base C P (slice_backward b d P L u) = base_pair b u.1 := rfl

theorem graph_forward_zero (h : quotient_section P r)
    (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (hv : Submodule.span ℂ (Set.range v) = P)
    (hp : plane_line P (d.symm z)) (he : d.symm z L = 1) :
    graph_forward b d h v 0 = (aeval (b 0),z) := by
  have hg := graph_tensor_line h hp.1 hv 0
  rw [graph_zero] at hg
  have hz := hg.unique_normalized (graph_tensor_test h hr ht _) hp he
  refine Prod.ext ?_ ?_
  · change aeval (b (graph_base C P 0)) = _
    rw [map_zero]
  · change d (graph_tensor h v 0) = z
    rw [hz,d.apply_symm_apply]

end BMSZ.Orbit.Eigenflag
