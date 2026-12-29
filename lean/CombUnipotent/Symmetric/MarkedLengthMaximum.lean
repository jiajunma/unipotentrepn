import CombUnipotent.Symmetric.MarkedSimpleAction

/-! # Maximal finite-dimensional subrepresentations -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory

theorem maximal_finite {G : Type} [Group G] (X : Action G) {A : Type} [PartialOrder A]
    (W : A → Submodule ℂ X.V) (h : WellFounded (fun P Q : A ↦ Q < P)) (Z : A) (hz : W Z = ⊥) :
    ∃ M : A, FiniteDimensional ℂ (W M) ∧ ∀ N : A, FiniteDimensional ℂ (W N) → ¬ M < N := by
  let E : Set A := {P | FiniteDimensional ℂ (W P)}
  have hne : E.Nonempty := by
    refine ⟨Z, ?_⟩
    change FiniteDimensional ℂ (W Z)
    rw [hz]
    infer_instance
  obtain ⟨M, hm, hmax⟩ := h.has_min E hne
  exact ⟨M, hm, hmax⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
