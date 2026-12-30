import CombUnipotent.Orbit.Eigenflag.GapObstruction
import CombUnipotent.Orbit.Eigenflag.SameBranchTangent

/-! # Exceptional pencils lie on different completed components -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {k j : ℕ} {Q : Submodule ℂ V}
  {H F : Module.End ℂ V} {x y : V}

variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {p q : minimalPrimes (image_completion T xs k b)}

/-- The branch of a scalar pencil determines its plane. -/
theorem distinct_pencil_branches (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hP : admissible C T xs k P) (hQ : admissible C T xs k Q) (n : Q ≠ P)
    (hh : parameter_direction C P H) (hf : parameter_direction C Q F)
    (a : line_on_branch T xs k b (⟨H,hh.1⟩,1) p.val)
    (d : line_on_branch T xs k b (⟨F,hf.1⟩,1) q.val) : p ≠ q := by
  rintro rfl
  exact (gap_obstruction hp hk h₂ he ht hc hP hQ n hh hf).2
    (same_branch_tangent hp hk h₂ he ht hc a d rfl)

/-- In an exceptional fibre the two signs of the matrix
direction, with the same scalar, give different branches. -/
theorem opposite_sign_branches (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (ho : exceptional o k xs = true)
    (hP : admissible C T xs k P) (hh : parameter_direction C P H)
    (a : line_on_branch T xs k b (⟨H,hh.1⟩,1) p.val)
    (d : line_on_branch T xs k b (-⟨H,hh.1⟩,1) q.val) : p ≠ q := by
  rintro rfl
  exact sign_obstruction hp hk h₂ he ht hc ho hP hh
    (same_branch_tangent hp hk h₂ he ht hc a d rfl)

end BMSZ.Orbit.Eigenflag
