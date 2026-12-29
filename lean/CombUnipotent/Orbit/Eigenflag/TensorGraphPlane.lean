import CombUnipotent.Orbit.Eigenflag.TensorFrame
import CombUnipotent.Orbit.Eigenflag.GraphTensor
import CombUnipotent.Orbit.Eigenflag.GraphChart
import CombUnipotent.Orbit.Eigenflag.UniqueTensor

/-! # The inverse graph and tensor formulas on the whole normalized chart -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}

/-- The reconstructed frame on P is a section of the projection,
because both operations preserve every test. -/
theorem tensor_frame_projection (h : quotient_section P r)
    (hl : separates_plane P L) (hr : ∀ i x, L i (r x) = 0)
    (he : p L = 1) (x : P) :
    base_projection h (tensor_frame L p x) = x := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply hl _ (P.sub_mem (base_projection h _).prop x.prop)
  intro i
  rw [map_sub,projection_test h hr,tensor_frame_test he,sub_self]

theorem tensor_graph_plane (h : quotient_section P r) (hl : separates_plane P L)
    (hd : finrank ℂ P = k) (hr : ∀ i x, L i (r x) = 0)
    (hp : plane_line Q p) (he : p L = 1) :
    graph_plane h (tensor_coordinate P L p) = Q := by
  let D := tensor_frame L p ∘ₗ P.subtype
  have hd' : range D = graph_plane h (tensor_coordinate P L p) :=
    graph_of_frame h D (LinearEquiv.refl ℂ P) (tensor_frame_projection h hl hr he)
  apply Submodule.eq_of_le_of_finrank_le
  · rw [← hd']
    rintro _ ⟨x,rfl⟩
    exact tensor_frame_mem hp he x
  · rw [graph_dimension,hd,hp.1]

/-- The linear formula on normalized tensors inverts the graph map. -/
theorem tensor_coordinate_graph (h : quotient_section P r) (hl : separates_plane P L)
    (hd : finrank ℂ P = k) (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (hv : Submodule.span ℂ (Set.range v) = P) (w : P →ₗ[ℂ] V ⧸ P) :
    tensor_coordinate P L (graph_tensor h v w) = w :=
  graph_injective h (tensor_graph_plane h hl hd hr
    (graph_tensor_line h hd hv w) (graph_tensor_test h hr ht w))

theorem graph_tensor_coordinate (h : quotient_section P r) (hl : separates_plane P L)
    (hd : finrank ℂ P = k) (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0)
    (hv : Submodule.span ℂ (Set.range v) = P)
    (hp : plane_line Q p) (he : p L = 1) :
    graph_tensor h v (tensor_coordinate P L p) = p := by
  have hg := graph_tensor_line h hd hv (tensor_coordinate P L p)
  rw [tensor_graph_plane h hl hd hr hp he] at hg
  exact hg.unique_normalized (graph_tensor_test h hr ht _) hp he

end BMSZ.Orbit.Eigenflag
