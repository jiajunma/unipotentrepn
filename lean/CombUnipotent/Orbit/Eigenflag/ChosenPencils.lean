import CombUnipotent.Orbit.Eigenflag.DistinctPencilBranches
import CombUnipotent.Orbit.Eigenflag.LocalBranchCount
import CombUnipotent.Orbit.Eigenflag.PencilBranch

/-! # Bijection from a choice of one pencil at each plane -/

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

/-- Choose a parameter direction separately over each plane.
The resulting assignment already exhausts the minimal primes. -/
theorem chosen_pencils_bijective (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hf : ∀ U, ∃ H, ∃ hh : parameter_direction C U.val H,
      line_on_branch T xs k b (⟨H,hh.1⟩,1) (f U).val) : Function.Bijective f := by
  have hcard : Nat.card (minimalPrimes (image_completion T xs k b)) =
      if exceptional o k xs then 2 else 1 :=
    (Nat.card_coe_set_eq _).trans (local_branch_count b hp hk h₂ he ht hc)
  have : Finite (minimalPrimes (image_completion T xs k b)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; split <;> norm_num)
  refine (Nat.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
  · intro U W huv
    obtain ⟨H,hh,ha⟩ := hf U
    obtain ⟨F,hf',hb⟩ := hf W
    by_contra hn
    exact distinct_pencil_branches hp hk h₂ he ht hc U.prop W.prop
      (fun h ↦ hn (Subtype.ext h.symm)) hh hf' ha hb huv
  · exact ((Nat.card_coe_set_eq {P | admissible C T xs k P}).trans
      (top_flag_count hp hk h₂ he ht hc)).trans hcard.symm

/-- Every scalar pencil over a given plane has the assigned
label, including pencils with a different parameter direction. -/
theorem chosen_pencils_all (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs))
    (hf : ∀ U, ∃ H, ∃ hh : parameter_direction C U.val H,
      line_on_branch T xs k b (⟨H,hh.1⟩,1) (f U).val)
    (U : central_planes C T xs k) (hh : parameter_direction C U.val H) :
    line_on_branch T xs k b (⟨H,hh.1⟩,1) (f U).val := by
  obtain ⟨p,ha,_⟩ := pencil_branch b hp hk h₂ he ht hc U.prop hh
  obtain ⟨W,rfl⟩ := (chosen_pencils_bijective hp hk h₂ he ht hc hf).2 p
  obtain ⟨F,hf',hb⟩ := hf W
  have hw : W.val = U.val := by
    by_contra hn
    exact distinct_pencil_branches hp hk h₂ he ht hc U.prop W.prop hn hh hf' ha hb rfl
  exact (Subtype.ext hw : W = U) ▸ ha

end BMSZ.Orbit.Eigenflag
