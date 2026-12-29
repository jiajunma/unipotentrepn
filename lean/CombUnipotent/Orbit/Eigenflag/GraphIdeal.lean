import CombUnipotent.Orbit.Eigenflag.GraphSubstitution
import CombUnipotent.Orbit.Eigenflag.CompletedIncidence

/-! # The exact ideals in the two incidence presentations -/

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

/-- The ring used by the formal graph chart at a chosen plane. -/
abbrev graph_ring (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)) (T : Module.End ℂ V)
    (xs : DualPart) (k : ℕ) (h : quotient_section P r) :=
  MvPolynomial ι ℂ ⧸ Ideal.span (chart_equations e T xs k h)

omit [FiniteDimensional ℂ V] in
theorem mem_graph_ideal (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)) (T : Module.End ℂ V)
    (xs : DualPart) (k : ℕ) (h : quotient_section P r) (p : MvPolynomial ι ℂ) :
    p ∈ Ideal.span (chart_equations e T xs k h) ↔
      ∀ y : chart_points C T xs k h, aeval (e y.val) p = 0 := by
  constructor
  · intro hp y
    have hi : Ideal.span (chart_equations e T xs k h) ≤ RingHom.ker (aeval (e y.val)).toRingHom :=
      Ideal.span_le.mpr fun _ hq ↦ hq y.val y.prop
    exact hi hp
  · intro hq
    exact Ideal.subset_span (show p ∈ chart_equations e T xs k h from
      fun y hy ↦ hq ⟨y,hy⟩)

omit [FiniteDimensional ℂ V] in
theorem mem_slice_ideal [Finite σ] (T : Module.End ℂ V) (xs : DualPart)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) (q : MvPolynomial σ (MvPolynomial τ ℂ)) :
    q ∈ cone_equations (flag_slice T xs b d L) ↔
      ∀ u : flag_slice T xs b d L, cone_eval u.val.1 u.val.2 q = 0 :=
  ⟨fun h u ↦ mem_cone_equations.mp h _ _ u.prop,
    fun h ↦ mem_cone_equations.mpr fun x z hz ↦ h ⟨(x,z),hz⟩⟩

end BMSZ.Orbit.Eigenflag
