import CombUnipotent.Orbit.Eigenflag.FlagConeClosed

/-! # The full eigenflag projection has polynomially closed image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}

/-- The family on the base, with the matrix coordinate translated
by T. The definition quantifies over the actual isotropic planes. -/
def incidence_image (C : ClassicalSpace V) (T : Module.End ℂ V)
    (xs : DualPart) (k : ℕ) : Set (C.g × ℂ) :=
  {y | ∃ P, incidence C xs k (T + y.1.val) y.2 P}

omit [FiniteDimensional ℂ V] in
theorem base_pair_eval (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) (y : C.g × ℂ) :
    base_pair b (aeval (b y)) = y := by
  simp only [base_pair,aeval_X,b.symm_apply_apply]

/-- Closed image of the full eigenflag projection. The equations
are on the base alone, and the fibre may be empty or have positive
dimension. -/
theorem incidence_image_closed [Finite τ] (ht : T ∈ C.g) (xs : DualPart)
    (k : ℕ) (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)) :
    ∃ J : Ideal (MvPolynomial τ ℂ), ∀ y : C.g × ℂ,
      y ∈ incidence_image C T xs k ↔ ∀ p ∈ J, aeval (b y) p = 0 := by
  have := brackets_finite (V := V) k
  let d := (Module.finBasis ℂ (Brackets V k)).equivFun
  obtain ⟨J,hJ⟩ := projective_image_closed (flag_cone_closed (xs := xs) (b := b) (d := d) ht)
    flag_cone_scale
  refine ⟨J,fun y ↦ ?_⟩
  have he := flag_projection_iff (T := T) (xs := xs) (b := b) (d := d) (aeval (b y))
  rw [base_pair_eval,hJ] at he
  exact he.symm

theorem incidence_image_hull [Finite τ] (ht : T ∈ C.g) {y : C.g × ℂ}
    (hy : in_hull b (incidence_image C T xs k) y) : y ∈ incidence_image C T xs k := by
  obtain ⟨J,hJ⟩ := incidence_image_closed ht xs k b
  exact (hJ y).mpr (fun p hp ↦ hy p (fun u hu ↦ (hJ u).mp hu p hp))

end BMSZ.Orbit.Eigenflag
