import CombUnipotent.Orbit.Eigenflag.ScalarLine

/-! # The point ideal on the scalar line -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

open MvPolynomial

variable {τ : Type} {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {s : MvPolynomial τ ℂ}

omit [FiniteDimensional ℂ V] in
theorem scalar_line_quotient {I : Ideal (MvPolynomial τ ℂ)}
    (he : I = RingHom.ker (scalar_line b).toRingHom)
    (hs : ∀ a, aeval (b a) s = a.2) :
    ∃ e : (MvPolynomial τ ℂ ⧸ I) ≃ₐ[ℂ] MvPolynomial Unit ℂ,
      ∀ f, e (Ideal.Quotient.mk _ f) = scalar_line b f := by
  subst I
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective (f := scalar_line b)
    (scalar_line_surjective hs),fun _ ↦ rfl⟩

/-- Ordinary coordinate ring of the line with the given scalar
as a coordinate and the given origin as its point ideal. -/
theorem empty_ring [Finite τ]
    (hp : Partition o xs) (h₂ : second xs ≤ 0) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [0])) (hs : ∀ a, aeval (b a) s = a.2) :
    ∃ e : projected_ring T xs 0 b ≃ₐ[ℂ] MvPolynomial Unit ℂ,
      e (Ideal.Quotient.mk _ s) = X () ∧
      (image_origin T xs 0 b).map e.toRingEquiv.toRingHom = idealOfVars Unit ℂ := by
  obtain ⟨e,he'⟩ := scalar_line_quotient (empty_equations b hp h₂ ht hc) hs
  refine ⟨e,(he' s).trans (scalar_line_X hs),?_⟩
  have he : e.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk (image_equations T xs 0 b)) =
      (scalar_line b).toRingHom := RingHom.ext he'
  rw [image_origin,Ideal.map_map,he]
  have hiff (f : MvPolynomial τ ℂ) :
      scalar_line b f ∈ idealOfVars Unit ℂ ↔ f ∈ idealOfVars τ ℂ := by
    rw [variables_test,variables_test,scalar_line_eval]
    rw [show b (0,0) = (fun _ ↦ 0) from _root_.map_zero b]
  ext u
  rw [Ideal.mem_map_iff_of_surjective _ (scalar_line_surjective hs)]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (hiff f).mpr hf
  · intro hu
    obtain ⟨f,rfl⟩ := scalar_line_surjective hs u
    exact ⟨f,(hiff f).mp hu,rfl⟩

end BMSZ.Orbit.Eigenflag
