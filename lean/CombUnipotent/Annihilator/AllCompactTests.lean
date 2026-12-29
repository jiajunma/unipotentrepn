import CombUnipotent.Annihilator.CompactExtension

/-! # Passing from irreducible compact tests to arbitrary finite-dimensional tests
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module BMSZ.AC BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical

variable {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  (ρ : Representation ℂ G X)

/-- In finite dimension restriction and passage to the quotient
suffice, even when the representation is not assumed continuous. -/
theorem compact_tests_of_irreducible
    (h : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (δ : Representation ℂ G E) [δ.IsIrreducible],
      FiniteDimensional ℂ (δ.IntertwiningMap ρ)) :
    FiniteTypes ρ := by
  have step (n : ℕ) : ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E],
      finrank ℂ E = n → ∀ δ : Representation ℂ G E, FiniteDimensional ℂ (compactMaps δ ρ) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E _ _ _ he δ
      rcases subsingleton_or_nontrivial E with hs | hs
      · have : Subsingleton (E →ₗ[ℂ] X) := ⟨by
          intro f g
          ext x
          rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
        exact Module.Finite.of_injective (0 : compactMaps δ ρ →ₗ[ℂ] ℂ)
          (fun _ _ _ ↦ Subsingleton.elim _ _)
      by_cases hi : δ.IsIrreducible
      · obtain ⟨e⟩ := compact_maps_equiv δ ρ
        have := h E δ
        exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
      have hne : Nontrivial (Subrepresentation δ) := by
        refine ⟨⊥, ⊤, fun e ↦ ?_⟩
        exact bot_ne_top (α := Submodule ℂ E) (congrArg Subrepresentation.toSubmodule e)
      have hex : ∃ U : Subrepresentation δ, U ≠ ⊥ ∧ U ≠ ⊤ := by
        by_contra! hn
        exact hi (IsSimpleOrder.of_forall_eq_top hn)
      obtain ⟨U, hb, ht⟩ := hex
      have hb' : U.toSubmodule ≠ ⊥ := fun e ↦ hb (Subrepresentation.toSubmodule_injective e)
      have ht' : U.toSubmodule ≠ ⊤ := fun e ↦ ht (Subrepresentation.toSubmodule_injective e)
      have hp : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hb'
      have hpos : 0 < finrank ℂ U.toSubmodule := Module.finrank_pos
      have hu : finrank ℂ U.toSubmodule < n := he ▸ Submodule.finrank_lt ht'
      have hq : finrank ℂ (E ⧸ U.toSubmodule) < n := by
        have hadd := U.toSubmodule.finrank_quotient_add_finrank
        omega
      have := ih _ hu _ rfl U.toRepresentation
      have := ih _ hq _ rfl U.quotient
      exact compact_extension δ ρ U
  intro E _ _ _ δ
  exact (compactMaps_finite_iff δ).mp (step _ E rfl δ)

theorem intertwiners_of_compact_tests (h : FiniteTypes ρ)
    {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (δ : Representation ℂ G E) : FiniteDimensional ℂ (δ.IntertwiningMap ρ) := by
  obtain ⟨e⟩ := compact_maps_equiv δ ρ
  have := finiteTypes_iff.mp h δ
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem HCModule.compact_tests {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} (X : HCModule S) : FiniteTypes X.action :=
  compact_tests_of_irreducible X.action X.admissible

end BMSZ.Counting.Continuation.AV
