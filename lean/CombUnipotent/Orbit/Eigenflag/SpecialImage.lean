import CombUnipotent.Orbit.Eigenflag.MoveIncidence
import CombUnipotent.Orbit.Eigenflag.ImageClosure

/-! # The special image of the punctured family is the saturated zero-block locus -/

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

/-- The matrix family before specializing the parameter. -/
theorem scalar_image [Finite τ] (ht : T ∈ C.g) (hp : Isotropic C P)
    (hd : finrank ℂ P = k) (A : C.g) (a : ℂ) :
    in_hull b (punctured_image C T xs k) (A,a) ↔
      ∃ f ∈ C.isometryGroup,
        ∃ N : Module.End ℂ (Isotropic.middle C P), N ∈ hp.adapted.space.g ∧
          (∀ i, powerRank N i ≤ ranks xs i) ∧
          ∃ X ∈ strict C P, f.conj (T + A.val) = hp.diagonal (a • 1) N + X := by
  rw [incidence_image_closure ht]
  exact saturated_incidence hp hd

/-- The geometric central fibre of the closure of the nonzero
eigenflag image, written with the zero block in the general-linear
factor and the full isometry group. -/
theorem special_image [Finite τ] (ht : T ∈ C.g) (hp : Isotropic C P)
    (hd : finrank ℂ P = k) (A : C.g) :
    in_hull b (punctured_image C T xs k) (A,0) ↔
      ∃ f ∈ C.isometryGroup,
        ∃ N : Module.End ℂ (Isotropic.middle C P), N ∈ hp.adapted.space.g ∧
          (∀ i, powerRank N i ≤ ranks xs i) ∧
          ∃ X ∈ strict C P, f.conj (T + A.val) = hp.diagonal 0 N + X := by
  simpa only [zero_smul] using (scalar_image (b := b) (xs := xs) ht hp hd A 0)

end BMSZ.Orbit.Eigenflag
