import CombUnipotent.Orbit.Eigenflag.GraphDual
import CombUnipotent.Orbit.Eigenflag.GraphChart

/-! # Inverse polynomial shear and the orthogonal complement in a graph chart -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

omit [FiniteDimensional ℂ V] in
theorem shear_inverse {D : Module.End ℂ V} (hd : ∀ x, D (D x) = 0) :
    Function.LeftInverse (⇑(1-D)) (⇑(1+D)) ∧ Function.RightInverse (⇑(1-D)) (⇑(1+D)) := by
  constructor <;> intro x <;>
    simp only [LinearMap.add_apply,LinearMap.sub_apply,one_apply_eq_self,map_add,map_sub,hd,
      add_zero,sub_zero,add_sub_cancel_right,sub_add_cancel]

/-- The inverse change of frames is polynomial. -/
def flatten_graph (h : quotient_section P r) (w : P →ₗ[ℂ] V ⧸ P) : V ≃ₗ[ℂ] V where
  toLinearMap := 1-graph_lift h w
  invFun := ⇑(1 + graph_lift h w)
  left_inv := (shear_inverse (graph_sq h w)).2
  right_inv := (shear_inverse (graph_sq h w)).1

omit [FiniteDimensional ℂ V] in
theorem flatten_plane (h : quotient_section P r) (w : P →ₗ[ℂ] V ⧸ P) :
    (graph_plane h w).map (flatten_graph h w).toLinearMap = P := by
  rw [graph_plane,← Submodule.map_comp,
    show (flatten_graph h w).toLinearMap.comp (1 + graph_lift h w) = LinearMap.id
      from LinearMap.ext (shear_inverse (graph_sq h w)).1,Submodule.map_id]

theorem graph_perp (C : ClassicalSpace V) (h : quotient_section P r)
    (w : P →ₗ[ℂ] V ⧸ P) :
    C.B.orthogonal (graph_plane h w) =
      (C.B.orthogonal P).map (1 + graph_contra C h w) := by
  apply le_antisymm
  · intro y hy
    have he := (shear_inverse (contra_sq C h w)).2 y
    refine ⟨_,fun x hx ↦ ?_,he⟩
    have ht : (1 + graph_lift h w) x ∈ graph_plane h w := ⟨x,hx,rfl⟩
    rw [← graph_frames C h w,he]
    exact hy _ ht
  · rintro _ ⟨y,hy,rfl⟩
    rw [BilinForm.mem_orthogonal_iff]
    rintro _ ⟨x,hx,rfl⟩
    rw [graph_frames]
    exact hy _ hx

end BMSZ.Orbit.Eigenflag
