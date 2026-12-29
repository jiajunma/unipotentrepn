import CombUnipotent.Orbit.Eigenflag.TensorGraphPlane
import CombUnipotent.Orbit.Eigenflag.SliceNumerator
import CombUnipotent.Orbit.Eigenflag.ChartValues

/-! # The graph and normalized tensor presentations of the incidence -/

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

/-- Project the graph chart to the matrix displacement and scalar. -/
def graph_base (C : ClassicalSpace V) (P : Submodule ℂ V) :
    ChartSpace C P →ₗ[ℂ] C.g × ℂ :=
  (LinearMap.fst ℂ _ _).prod (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)

/-- The forward change of coordinates preserves the base and takes
the Plücker vector of the graph frame. -/
def graph_forward (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (h : quotient_section P r) (v : Fin k → V) (y : ChartSpace C P) :
    (MvPolynomial τ ℂ →ₐ[ℂ] ℂ) × (σ → ℂ) :=
  (aeval (b (graph_base C P y)),d (graph_tensor h v y.2.2))

/-- The inverse reads the base and applies a linear map to the
relative coordinates. -/
def slice_backward (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (P : Submodule ℂ V) (L : Fin k → Dual ℂ V)
    (u : (MvPolynomial τ ℂ →ₐ[ℂ] ℂ) × (σ → ℂ)) : ChartSpace C P :=
  ((base_pair b u.1).1,(base_pair b u.1).2,tensor_coordinate P L (d.symm u.2))

omit [FiniteDimensional ℂ V] in
theorem graph_forward_mem [Finite σ] (h : quotient_section P r) (hd : finrank ℂ P = k)
    (hr : ∀ i x, L i (r x) = 0) (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (hv : Submodule.span ℂ (Set.range v) = P)
    (hy : y ∈ chart_points C T xs k h) : graph_forward b d h v y ∈ flag_slice T xs b d L := by
  unfold graph_forward
  rw [flag_slice_iff,base_pair_eval,d.symm_apply_apply]
  exact ⟨Or.inr ⟨_,hy,graph_tensor_line h hd hv _⟩,graph_tensor_test h hr ht _⟩

theorem slice_backward_mem [Finite σ] (h : quotient_section P r)
    (hl : separates_plane P L) (hd : finrank ℂ P = k) (hr : ∀ i x, L i (r x) = 0)
    (hz : (x,z) ∈ flag_slice T xs b d L) :
    slice_backward b d P L (x,z) ∈ chart_points C T xs k h := by
  obtain ⟨he,Q,hi,hq⟩ := flag_slice_data hz
  change incidence C xs k _ _ (graph_plane h (tensor_coordinate P L (d.symm z)))
  rw [tensor_graph_plane h hl hd hr hq he]
  exact hi

end BMSZ.Orbit.Eigenflag
