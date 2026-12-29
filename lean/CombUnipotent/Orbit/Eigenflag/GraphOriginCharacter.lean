import CombUnipotent.Orbit.Eigenflag.GraphRingEquiv
import CombUnipotent.Orbit.Eigenflag.EquationPoint
import CombUnipotent.Orbit.Eigenflag.ProjectedRing

/-! # Evaluation at the origin of the graph chart -/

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
/-- The ideal used by the completed graph calculation is the
kernel of evaluation at the origin in the graph chart. -/
theorem graph_origin_character [Finite ι] (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ))
    {h : quotient_section P r} (hz : 0 ∈ chart_points C T xs k h) :
    ∃ q : graph_ring e T xs k h →ₐ[ℂ] ℂ,
      variable_ideal (chart_equations e T xs k h) = RingHom.ker q.toRingHom ∧
      ∀ f, q (Ideal.Quotient.mk _ f) = aeval (e 0) f := by
  let a : MvPolynomial ι ℂ →ₐ[ℂ] ℂ := aeval (e 0)
  have hi : Ideal.span (chart_equations e T xs k h) ≤ RingHom.ker a.toRingHom :=
    fun f hf ↦ (mem_graph_ideal e T xs k h f).mp hf ⟨0,hz⟩
  let q := image_pullback a hi
  have hv (f) : f ∈ idealOfVars ι ℂ ↔ a f = 0 := by
    unfold a
    rw [map_zero]
    exact variables_test f
  refine ⟨q,?_,fun _ ↦ rfl⟩
  apply le_antisymm
  · rw [variable_ideal,Ideal.map_le_iff_le_comap]
    exact fun f hf ↦ (hv f).mp hf
  · intro x hx
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem _ ((hv f).mpr hx)

omit [FiniteDimensional ℂ V] in
theorem graph_origin_of_flag [Finite ι] (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ))
    (h : quotient_section P r) (ht : T ∈ C.g) (hP : admissible C T xs k P) :
    ∃ q : graph_ring e T xs k h →ₐ[ℂ] ℂ,
      variable_ideal (chart_equations e T xs k h) = RingHom.ker q.toRingHom ∧
      ∀ f, q (Ideal.Quotient.mk _ f) = aeval (e 0) f :=
  graph_origin_character e ((chart_origin h ht).mpr hP)

end BMSZ.Orbit.Eigenflag
