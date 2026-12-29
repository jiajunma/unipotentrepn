import CombUnipotent.Orbit.Eigenflag.GraphPlane

/-! # Polynomial frames for the perpendicular graph -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

/-- The linear variation of the frame for the perpendicular. -/
def graph_contra (C : ClassicalSpace V) (h : quotient_section P r) :
    (P →ₗ[ℂ] V ⧸ P) →ₗ[ℂ] Module.End ℂ V :=
  -(C.bilAdjoint C ∘ₗ graph_lift h)

theorem graph_pairing (C : ClassicalSpace V) (h : quotient_section P r)
    (w : P →ₗ[ℂ] V ⧸ P) (x y : V) :
    C.B (graph_lift h w x) y + C.B x (graph_contra C h w y) = 0 := by
  change _ + C.B x (-(C.bilAdjoint C (graph_lift h w) y)) = _
  rw [map_neg,C.bilAdjoint_spec,add_neg_cancel]

theorem contra_sq (C : ClassicalSpace V) (h : quotient_section P r)
    (w : P →ₗ[ℂ] V ⧸ P) (y : V) :
    graph_contra C h w (graph_contra C h w y) = 0 := by
  apply C.form_ext_right
  intro x
  have ha := graph_pairing C h w x (graph_contra C h w y)
  have hb := graph_pairing C h w (graph_lift h w x) y
  rw [graph_sq,map_zero,LinearMap.zero_apply,zero_add] at hb
  rwa [hb,zero_add,← map_zero (C.B x)] at ha

theorem graph_frames (C : ClassicalSpace V) (h : quotient_section P r)
    (w : P →ₗ[ℂ] V ⧸ P) (x y : V) :
    C.B ((1 + graph_lift h w) x) ((1 + graph_contra C h w) y) = C.B x y := by
  have hb := graph_pairing C h w (graph_lift h w x) y
  rw [graph_sq,map_zero,LinearMap.zero_apply,zero_add] at hb
  simp only [LinearMap.add_apply,one_apply_eq_self,map_add,hb,add_zero]
  linear_combination graph_pairing C h w x y

end BMSZ.Orbit.Eigenflag
