import CombUnipotent.Annihilator.Quotients
import Mathlib.RingTheory.FiniteLength

/-! # Building labelled series from the simple layers of a finite-length module
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

theorem series_of_covers {I : Type} (Y : I → Fibre R) (hf : IsFiniteLength R V)
    (h : ∀ U T : Submodule R V, U ⋖ T → ∃ i,
      Nonempty (Factor (differentiated R V) (Y i) (U.restrictScalars ℂ) (T.restrictScalars ℂ))) :
  ∃ l, Series (differentiated R V) Y ⊤ l := by
  obtain ⟨s, hb, ht⟩ := isFiniteLength_iff_exists_compositionSeries.mp hf
  have H : ∀ i, ∃ l, Series (differentiated R V) Y ((s i).restrictScalars ℂ) l := by
    intro i
    refine Fin.induction ?_ ?_ i
    · change ∃ l, Series (differentiated R V) Y ((s.head).restrictScalars ℂ) l
      rw [hb, Submodule.restrictScalars_bot]
      exact ⟨[], .nil⟩
    · intro j ih
      obtain ⟨k, ⟨f⟩⟩ := h _ _ (s.step j)
      obtain ⟨l, hl⟩ := ih
      exact ⟨l ++ [k], .add hl (fun _ hx ↦ (s.step j).le hx) f⟩
  obtain ⟨l, hl⟩ := H (Fin.last _)
  change Series (differentiated R V) Y ((s.last).restrictScalars ℂ) l at hl
  rw [ht, Submodule.restrictScalars_top] at hl
  exact ⟨l, hl⟩

end BMSZ.Counting.Continuation.AV.Composition
