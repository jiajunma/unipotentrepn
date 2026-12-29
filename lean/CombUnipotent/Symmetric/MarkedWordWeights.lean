import CombUnipotent.Symmetric.MarkedWordModel

/-! # Realization of each integral weight on the entire complex linear group -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)

/-- Occurrence in a regular representation equipped with an entire weight basis. -/
def WordWeight (w : Fin n → ℤ) : Prop :=
  ∃ (M : IntegralModel B) (i : M.label), M.weights i = w

theorem zero_word_weight : WordWeight B 0 := ⟨emptyWord B, (), rfl⟩

theorem add_word_weight (u v : Fin n → ℤ) (hu : WordWeight B u) (hv : WordWeight B v) :
    WordWeight B (u + v) := by
  obtain ⟨M, i, rfl⟩ := hu
  obtain ⟨N, j, rfl⟩ := hv
  exact ⟨M.tensor N, (i, j), rfl⟩

theorem single_word_weight (i : Fin n) (k : ℤ) : WordWeight B (Pi.single i k) := by
  apply signed_additive_induction (fun d ↦ WordWeight B (Pi.single i d))
  · simpa using zero_word_weight B
  · exact ⟨standardWord B, i, rfl⟩
  · exact ⟨dualWord B, i, rfl⟩
  · intro d e hd he
    rw [Pi.single_add]
    exact add_word_weight B _ _ hd he

theorem word_weight (w : Fin n → ℤ) : WordWeight B w :=
  integral_grid_induction (WordWeight B) (zero_word_weight B)
    (add_word_weight B) (single_word_weight B) w

theorem realize_integral_weight (a : S n) (β : Fin n → ℤ) :
    ∃ (M : IntegralModel B) (i : M.label), FiniteDimensional ℂ M.space ∧
      M.weights i = arrange a β ∧ M.basis i ≠ 0 ∧
      ∀ z, M.act (diag B z) (M.basis i) = monomial (arrange a β) z • M.basis i := by
  obtain ⟨M, i, hi⟩ := word_weight B (arrange a β)
  refine ⟨M, i, M.finite B, hi, M.basis.ne_zero i, ?_⟩
  rw [← hi]
  exact M.eigen i

theorem realize_complex_factor (a : S n) (β : Fin n → ℤ) :
    ∃ (M : IntegralModel B) (i : M.label), M.basis i ≠ 0 ∧
      ∀ g : (diag B).range, M.act g.val (M.basis i) =
        complexFactor B a β g • M.basis i := by
  obtain ⟨M, i, _, _, hi, h⟩ := realize_integral_weight B a β
  refine ⟨M, i, hi, ?_⟩
  intro g
  obtain ⟨z, rfl⟩ := (complexFrame B).surjective g
  rw [complexFactor_diag]
  exact h z

end BMSZ.Counting.Symmetric.Marked.Cartan
