import CombUnipotent.Annihilator.FiniteDominant

/-! # Dominant simple modules in every allowed tensor system
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}

theorem Flag.Roots.Lattice.dominant_flag (Q : R.Lattice)
    (δ : Q.Q) (hδ : R.DominantWeight δ.val) :
    ∃ (M : Fibre D.U) (s : Multiset Q.Q), R.IsSimpleQuotient (δ.val + R.rho) M ∧
      Flag.Roots.WeightsOf (B := B) Q.Q M s ∧ s.count δ = 1 ∧
      ∀ β ∈ s, β ≠ δ →
        ∃ l : List R.positive, l ≠ [] ∧ β.val + (l.map Subtype.val).sum = δ.val := by
  have := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  obtain ⟨q, hq, hr, hd⟩ := R.root_geometry.dominant 0
  rw [zero_add] at hr hd
  exact R.dominant_modules.weight_flag (Q := Q) ⟨q, Q.roots hq⟩ hr hd δ hδ

/-- Exhaustivity preserves the full multiset of the simple quotient,
including the distinguished highest weight with multiplicity one. -/
theorem Tensors.dominant_representative (T : Tensors Q)
    (δ : Q.Q) (hδ : R.DominantWeight δ.val) :
    ∃ (M : Fibre D.U) (f : T.F), R.IsSimpleQuotient (δ.val + R.rho) M ∧
      Equivalent M (T.obj f) ∧ Flag.Roots.WeightsOf (B := B) Q.Q M (T.weights f) ∧
      (T.weights f).count δ = 1 ∧ ∀ β ∈ T.weights f, β ≠ δ →
        ∃ l : List R.positive, l ≠ [] ∧ β.val + (l.map Subtype.val).sum = δ.val := by
  obtain ⟨M, s, hM, hw, hc, hl⟩ := Q.dominant_flag δ hδ
  obtain ⟨f, hf, rfl⟩ := T.complete M s hw
  exact ⟨M, f, hM, hf, hw, hc, hl⟩

end BMSZ.Counting.Continuation.AV
