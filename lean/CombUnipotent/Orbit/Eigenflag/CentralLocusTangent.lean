import CombUnipotent.Orbit.Eigenflag.CentralLocus
import CombUnipotent.Orbit.Eigenflag.EquationTangentTest

/-! # Recovering infinitesimal motion on the reduced central image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ δ : Type} [Finite τ]
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {S : Set (C.g × ℂ)}
  {a c : τ → TrivSqZeroExt ℂ ℂ}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

/-- The scalar-zero reduced image contains the point of the
induced orbit even at arbitrary insertion depth. -/
theorem central_locus_origin (hp : Partition o xs) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k])) : 0 ∈ central_locus C T xs k := by
  let e := (Module.finBasis ℂ (C.g × ℂ)).equivFun
  have ha : HasColumns (T + (0 : C.g).val) (glInduce o xs [k]) := by
    simpa only [Submodule.coe_zero, add_zero] using hc
  exact ⟨(incidence_image_closure (b := e) ht).mp
    (central_attainment (b := e) ht hp ha).1,rfl⟩

/-- At the induced orbit, restriction to the orbit and scalar
coordinates is injective on the tangent space of the reduced
central locus. There is no hypothesis on the insertion position. -/
theorem central_locus_tangent (hp : Partition o xs)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [k]))
    (hq : ∀ x : orbit_directions C T, q ⟨x,directions_le ht x.prop⟩ = x)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    ∃ p : MvPolynomial τ ℂ ⧸ Ideal.span (vanishing_set b (central_locus C T xs k)) →ₐ[ℂ] ℂ,
      (∀ f, p (Ideal.Quotient.mk _ f) = aeval (b 0) f) ∧
      tangent_injective p (equation_coordinates _ W) := by
  obtain ⟨p,heval⟩ := vanishing_point (central_locus_origin hp ht hc) b
  refine ⟨p,heval,equation_tangent_injective (fun i ↦ ?_) ?_⟩
  · rw [heval,aeval_X,map_zero]
    rfl
  · exact fun _ _ ↦ bounded_tangent_separation ht hc.nilpotent
      (central_locus_bound hp he ht hc) hq hw

end BMSZ.Orbit.Eigenflag
