import CombUnipotent.Orbit.Eigenflag.ChartValues

/-! # Dual minor equations for the moving middle -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {σ : Type*} [Finite σ] {e : ChartSpace C P ≃ₗ[ℂ] (σ → ℂ)}
  {a : σ → TrivSqZeroExt ℂ ℂ} {h : quotient_section P r}

/-- Restriction followed by projection, linear in the operator. -/
def middle_linear (C : ClassicalSpace V) (P : Submodule ℂ V) :
    Module.End ℂ V →ₗ[ℂ] C.B.orthogonal P →ₗ[ℂ] V ⧸ P where
  toFun := middle_map C P
  map_add' x y := by ext; simp [middle_map]
  map_smul' b x := by ext; simp [middle_map]

theorem chart_middle (h : quotient_section P r) (T : Module.End ℂ V)
    (ha : ∀ i, (a i).fst = 0) (i : ℕ) :
    vector_value e a (fun z ↦ graph_middle C h z.2.2 (T + z.1.val) i)
      (middle_map C P (power_variation T (affine_direction e a).1.val i +
        T^i * graph_contra C h (affine_direction e a).2.2 -
        graph_lift h (affine_direction e a).2.2 * T^i)) := by
  have hu := chart_graph e ha
  have hc := vector_value.const e a (1 : Module.End ℂ V)
  have h₁ := hc.sub (hu.map (graph_lift h))
  have h₂ := hc.add (hu.map (graph_contra C h))
  have hp := (chart_matrix e ha T).pow i
  have hm := h₁.mul (hp.mul h₂)
  simp only [Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,map_zero,
    add_zero,zero_add,sub_zero,zero_sub,one_mul,mul_one,neg_mul] at hm
  rw [neg_add_eq_sub] at hm
  exact hm.map (middle_linear C P)

theorem chart_minors (ht : T ∈ C.g) (hd : finrank ℂ P = k)
    (ha : polynomial_velocity (vanishing_set e (chart_points C T xs k h)) a)
    (i : ℕ) :
    minor_equations (middle_map C P (T^i))
      (middle_map C P (power_variation T (affine_direction e a).1.val i +
        T^i * graph_contra C h (affine_direction e a).2.2 -
        graph_lift h (affine_direction e a).2.2 * T^i)) (ranks xs i) := by
  have hd' := (chart_middle (e := e) h T ha.1 i).minors ha (n := ranks xs i)
    (fun z hz ↦ ((graph_incidence h ht hd z.1 z.2.1 z.2.2).mp hz).2.2 i)
  simp only [Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,add_zero,graph_middle_zero] at hd'
  exact hd'

end BMSZ.Orbit.Eigenflag
