import CombUnipotent.Orbit.Eigenflag.CartanPolynomial

/-! # The action on the ordinary pointed image ring -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

open MvPolynomial

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}

/-- The actual projected coordinate algebra has an involution
which preserves the ideal defining completion. -/
theorem cartan_ordinary (xs : DualPart) (k : ℕ)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (ht : T ∈ C.p) :
    ∃ f : projected_ring T xs k b →ₐ[ℂ] projected_ring T xs k b,
      Function.Involutive f ∧
      (∀ a, f (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (cartan_polynomial b a)) ∧
      (image_origin T xs k b).map f.toRingHom ≤ image_origin T xs k b := by
  let I := image_equations T xs k b
  have hi : I ≤ I.comap (cartan_polynomial b).toRingHom :=
    fun _ ha ↦ cartan_polynomial_image ht ha
  let f := Ideal.quotientMapₐ I (cartan_polynomial b) hi
  refine ⟨f,?_,fun _ ↦ rfl,?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (cartan_polynomial b (cartan_polynomial b a)) = _
    rw [cartan_polynomial_sq]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective).mp hx
    exact Ideal.mem_map_of_mem _ (cartan_polynomial_point (b := b) ha)

end BMSZ.Orbit.Eigenflag
