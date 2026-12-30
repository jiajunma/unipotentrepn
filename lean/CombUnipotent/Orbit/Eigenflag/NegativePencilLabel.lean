import CombUnipotent.Orbit.Eigenflag.PencilLabelling
import CombUnipotent.Orbit.Eigenflag.NegativePencilImage
import CombUnipotent.Orbit.Eigenflag.GapChoice

/-! # The direction with reversed matrix component selects the opposite label -/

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

variable {f : central_planes C T xs k → minimalPrimes (image_completion T xs k b)}

variable {l : central_planes C T xs k ≃ minimalPrimes (image_completion T xs k b)}

/-- Negating only the matrix velocity selects precisely
the opposite label, also for a singleton fibre. -/
theorem negative_pencil_label (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hl : pencil_labels l) (U W : central_planes C T xs k)
    (hh : parameter_direction C U.val H) :
    line_on_branch T xs k b (-⟨H,hh.1⟩,1) (l W).val ↔
      opposite C T xs k U.val W.val := by
  have h (R : central_planes C T xs k)
      (ha : line_on_branch T xs k b (-⟨H,hh.1⟩,1) (l R).val) :
      opposite C T xs k U.val R.val := by
    refine (opposite_iff hp hk h₂ he ht hc).mpr ⟨U.prop,R.prop,?_,?_⟩
    · exact fun n ↦ (second_plane_iff hp hk h₂ he ht hc U.prop).mp ⟨_,R.prop,n⟩
    · intro ho e
      exact opposite_sign_branches hp hk h₂ he ht hc ho U.prop hh (hl.line U hh) ha
        (congrArg l (Subtype.ext e.symm))
  refine ⟨h W,fun ho ↦ ?_⟩
  obtain ⟨p,ha,_⟩ := line_branch_unique b hp hk h₂ he ht hc
    (negative_pencil_in_image ht U.prop hh) rfl
  obtain ⟨R,rfl⟩ := l.surjective p
  have e : R = W := Subtype.ext (opposite_unique (h R ha) ho)
  exact e ▸ ha

end BMSZ.Orbit.Eigenflag
