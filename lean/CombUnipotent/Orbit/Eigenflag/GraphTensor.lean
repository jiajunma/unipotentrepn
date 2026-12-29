import CombUnipotent.Orbit.Eigenflag.BracketSection
import CombUnipotent.Orbit.Eigenflag.GraphProjection

/-! # Normalized exterior tensors of graph planes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}

/-- The image of the initial frame under the affine graph map. -/
def graph_frame (h : quotient_section P r) (v : Fin k → V)
    (w : P →ₗ[ℂ] V ⧸ P) : Fin k → V :=
  fun j ↦ (1 + graph_lift h w) (v j)

/-- Normalized forward tensor in the graph chart. -/
def graph_tensor (h : quotient_section P r) (v : Fin k → V)
    (w : P →ₗ[ℂ] V ⧸ P) : Brackets V k :=
  plucker (graph_frame h v w)

omit [FiniteDimensional ℂ V] in
theorem graph_frame_test (h : quotient_section P r) (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0) (w : P →ₗ[ℂ] V ⧸ P)
    (i j : Fin k) : L i (graph_frame h v w j) = if i = j then 1 else 0 := by
  change L i (v j + r _) = _
  rw [map_add,hr,add_zero,ht]

omit [FiniteDimensional ℂ V] in
theorem graph_tensor_test (h : quotient_section P r) (hr : ∀ i x, L i (r x) = 0)
    (ht : ∀ i j, L i (v j) = if i = j then 1 else 0) (w : P →ₗ[ℂ] V ⧸ P) :
    graph_tensor h v w L = 1 := by
  rw [graph_tensor,plucker_det,show (Matrix.of fun i j ↦ L i (graph_frame h v w j)) = 1 from
    Matrix.ext fun i j ↦ (graph_frame_test h hr ht w i j).trans Matrix.one_apply.symm,
    Matrix.det_one]

omit [FiniteDimensional ℂ V] in
theorem graph_tensor_line (h : quotient_section P r) (hd : finrank ℂ P = k)
    (hv : Submodule.span ℂ (Set.range v) = P) (w : P →ₗ[ℂ] V ⧸ P) :
    plane_line (graph_plane h w) (graph_tensor h v w) := by
  have hm (j) : v j ∈ P := hv ▸ Submodule.subset_span (Set.mem_range_self j)
  exact ⟨(graph_dimension h w).trans hd,graph_frame h v w,1,
    fun j ↦ ⟨v j,hm j,rfl⟩,(one_smul _ _).symm⟩

end BMSZ.Orbit.Eigenflag
