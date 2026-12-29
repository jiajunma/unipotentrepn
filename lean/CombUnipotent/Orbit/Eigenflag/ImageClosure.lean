import CombUnipotent.Orbit.Eigenflag.PencilHull

/-! # The closed image is the closure of its noncentral part -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}

variable {y : C.g × ℂ}

/-- On geometric points the eigenflag image is exactly the
polynomial closure of its punctured part. -/
theorem incidence_image_closure [Finite τ] (ht : T ∈ C.g) :
    in_hull b (punctured_image C T xs k) y ↔ y ∈ incidence_image C T xs k := by
  constructor
  · intro hy
    exact incidence_image_hull (b := b) ht fun p hp ↦ hy p (fun a ha ↦ hp a ha.1)
  · intro hy
    by_cases ha : y.2 = 0
    · obtain ⟨A,a⟩ := y
      change a = 0 at ha
      subst a
      obtain ⟨P,hp⟩ := hy
      exact pencil_hull ht ((incidence_zero (C.g.add_mem ht A.prop)).mp hp)
    · exact fun _ hp ↦ hp y ⟨hy,ha⟩

theorem central_fibre [Finite τ] (ht : T ∈ C.g) (A : C.g) :
    in_hull b (punctured_image C T xs k) (A,0) ↔
      ∃ P, admissible C (T + A.val) xs k P := by
  rw [incidence_image_closure ht]
  exact exists_congr fun _ ↦ incidence_zero (C.g.add_mem ht A.prop)

end BMSZ.Orbit.Eigenflag
