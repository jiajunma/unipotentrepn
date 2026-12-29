import CombUnipotent.Orbit.Eigenflag.CentralMaximum
import CombUnipotent.Orbit.Eigenflag.TopFlags

/-! # The corrected columns and exact flags at a geometric maximum -/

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

/-- The corrected range of (9.35) in the actual degeneration.
The two column expressions agree as ranks, allowing trailing zeros. -/
theorem central_three_columns [Finite τ] (ht : T ∈ C.g) (hp : Partition o xs)
    (he : C.ε = if o then 1 else -1) (hd : finrank ℂ V = xs.sum + 2*k)
    (hk : 0 < k) (h₂ : second xs ≤ k) (A : C.g) :
    central_maximum b T xs k A ↔ HasColumns (T + A.val) (induce o k xs) := by
  rw [central_maximum_iff ht hp he hd]
  exact ⟨fun h i ↦ (h i).trans (diagram_ranks (glInduce_zero hp hk h₂) i),
    top_columns hp hk h₂⟩

/-- At a geometric maximum all middle ranks are exact and the
exceptional condition counts distinct flags before multiplicities. -/
theorem central_flags [Finite τ] (ht : T ∈ C.g) (hp : Partition o xs)
    (he : C.ε = if o then 1 else -1) (hd : finrank ℂ V = xs.sum + 2*k)
    (hk : 0 < k) (h₂ : second xs ≤ k) {A : C.g} (hm : central_maximum b T xs k A) :
    (∀ P, incidence C xs k (T + A.val) 0 P ↔ Flag C (T + A.val) xs [k] P) ∧
    {P | incidence C xs k (T + A.val) 0 P}.ncard = if exceptional o k xs then 2 else 1 := by
  have hc := (central_three_columns ht hp he hd hk h₂ A).mp hm
  have ha := C.g.add_mem ht A.prop
  refine ⟨fun P ↦ (incidence_zero ha).trans (top_middle hp hk h₂ ha hc),?_⟩
  have heq : {P | incidence C xs k (T + A.val) 0 P} =
      {P | admissible C (T + A.val) xs k P} := Set.ext fun _ ↦ incidence_zero ha
  rw [heq,top_flag_count hp hk h₂ he ha hc]

end BMSZ.Orbit.Eigenflag
