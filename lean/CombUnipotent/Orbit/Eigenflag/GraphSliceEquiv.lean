import CombUnipotent.Orbit.Eigenflag.GraphForward

/-! # Equivalence over the original matrix and scalar -/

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

theorem graph_forward_left (h : quotient_section P r) (hl : separates_plane P L)
    (hd : finrank ℂ P = k) (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (hv : Submodule.span ℂ (Set.range v) = P) (y : ChartSpace C P) :
    slice_backward b d P L (graph_forward b d h v y) = y := by
  simp only [slice_backward,graph_forward,base_pair_eval,d.symm_apply_apply,
    tensor_coordinate_graph h hl hd hr ht hv]
  rfl

theorem graph_forward_right [Finite σ] (h : quotient_section P r) (hl : separates_plane P L)
    (hd : finrank ℂ P = k) (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (hv : Submodule.span ℂ (Set.range v) = P) (hz : (x,z) ∈ flag_slice T xs b d L) :
    graph_forward b d h v (slice_backward b d P L (x,z)) = (x,z) := by
  obtain ⟨he,Q,_,hq⟩ := flag_slice_data hz
  apply Prod.ext
  · exact eval_base_pair b x
  · change d (graph_tensor h v (tensor_coordinate P L (d.symm z))) = z
    rw [graph_tensor_coordinate h hl hd hr ht hv hq he,d.apply_symm_apply]

/-- The whole reduced incidence in the graph chart corresponds
to the normalized tensor slice, over the original base. -/
def graph_slice_equiv [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (h : quotient_section P r) (hl : separates_plane P L)
    (hd : finrank ℂ P = k) (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (hv : Submodule.span ℂ (Set.range v) = P) :
    chart_points C T xs k h ≃ flag_slice T xs b d L where
  toFun y := ⟨graph_forward b d h v y,graph_forward_mem h hd hr ht hv y.prop⟩
  invFun u := ⟨slice_backward b d P L u,slice_backward_mem h hl hd hr u.prop⟩
  left_inv y := Subtype.ext (graph_forward_left h hl hd hr ht hv y.val)
  right_inv u := Subtype.ext (graph_forward_right h hl hd hr ht hv u.prop)

end BMSZ.Orbit.Eigenflag
