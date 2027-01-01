import CombUnipotent.LeviExtension.SlicePrincipal

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
variable {A X : Type} [CommRing A]

/-- Maximal vanishing ideal among the nonempty principal opens. -/
theorem slice_principal_max
    [IsNoetherianRing A] [Nonempty X]
    (χ : X → A →+* ℂ) :
    ∃ s : A, (∃ x : X, χ x s ≠ 0) ∧ ∀ r : A, (∃ x : X, χ x r ≠ 0) → ¬principalEquations χ s < principalEquations χ r := by
  classical
  let S : Set (Submodule A A) :=
    {J : Submodule A A |
      ∃ r : A, (∃ x : X, χ x r ≠ 0) ∧ J = principalEquations χ r}
  have hS : S.Nonempty := by
    refine ⟨principalEquations χ 1, ?_⟩
    change ∃ r : A, (∃ x : X, χ x r ≠ 0) ∧
      principalEquations χ 1 = principalEquations χ r
    refine ⟨1, ?_, rfl⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x, by simp⟩
  obtain ⟨J, hJ, hmax⟩ :=
    ((set_has_maximal_iff_noetherian (R := A) (M := A)).mpr inferInstance) S hS
  change ∃ r : A, (∃ x : X, χ x r ≠ 0) ∧
    J = principalEquations χ r at hJ
  rcases hJ with ⟨s, hs, hJs⟩
  subst J
  refine ⟨s, hs, ?_⟩
  intro r hr
  apply hmax (principalEquations χ r)
  change ∃ t : A, (∃ x : X, χ x t ≠ 0) ∧
    principalEquations χ r = principalEquations χ t
  exact ⟨r, hr, rfl⟩

end BMSZ.Theory.LeviExtension.Effective
