import CombUnipotent.Orbit.Eigenflag.ChosenPencils

/-! # Canonical identification of central planes with the minimal primes -/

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

/-- Each prime is characterized by every scalar pencil over
its label, with no preferred lift of the parameter. -/
def pencil_labels (l : central_planes C T xs k ≃ minimalPrimes (image_completion T xs k b)) :
    Prop :=
  ∀ U : central_planes C T xs k, ∀ H, ∀ hh : parameter_direction C U.val H,
    ∀ p : minimalPrimes (image_completion T xs k b),
      line_on_branch T xs k b (⟨H,hh.1⟩,1) p.val ↔ p = l U

omit [FiniteDimensional ℂ V] [Finite τ] in
theorem pencil_labels.line (hl : pencil_labels l)
    (U : central_planes C T xs k) (hh : parameter_direction C U.val H) :
    line_on_branch T xs k b (⟨H,hh.1⟩,1) (l U).val :=
  (hl U H hh _).mpr rfl

/-- The pencil characterization gives a canonical labelling
of the completed components by the central planes. -/
theorem pencil_labelling (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) :
    ∃! l : central_planes C T xs k ≃ minimalPrimes (image_completion T xs k b),
      pencil_labels l := by
  have ha (U : central_planes C T xs k) :
      ∃ p : minimalPrimes (image_completion T xs k b), ∃ H,
        ∃ hh : parameter_direction C U.val H,
          line_on_branch T xs k b (⟨H,hh.1⟩,1) p.val := by
    obtain ⟨H,hh⟩ := parameter_exists U.prop.1
    obtain ⟨p,h,_⟩ := pencil_branch b hp hk h₂ he ht hc U.prop hh
    exact ⟨p,H,hh,h⟩
  choose f hf using ha
  let l := Equiv.ofBijective f (chosen_pencils_bijective hp hk h₂ he ht hc hf)
  have hl : pencil_labels l := by
    intro U H hh p
    have h : line_on_branch T xs k b (⟨H,hh.1⟩,1) (l U).val :=
      chosen_pencils_all hp hk h₂ he ht hc hf U hh
    obtain ⟨r,_,hu,_⟩ := pencil_branch b hp hk h₂ he ht hc U.prop hh
    exact ⟨fun h' ↦ (hu p h').trans (hu _ h).symm,fun h' ↦ h'.symm ▸ h⟩
  refine ⟨l,hl,fun l' hl' ↦ Equiv.ext fun U ↦ ?_⟩
  obtain ⟨H,hh⟩ := parameter_exists U.prop.1
  exact (hl U H hh _).mp (hl'.line U hh)

end BMSZ.Orbit.Eigenflag
