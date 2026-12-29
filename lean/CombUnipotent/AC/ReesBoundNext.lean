import CombUnipotent.AC.Filtration
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Bound the next filtration space by all Lie directions
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]

theorem next_bounded (F : Layers V X) {L : Type} [AddCommGroup L] [Module ℂ L]
    (D : L →ₗ[ℂ] End ℂ X) (e : Coordinate V → L) (ha : ∀ a, F.act a = D (e a)) (n : ℕ) :
  F.nextSpace n ≤ F.space n ⊔ Submodule.span ℂ {y | ∃ l x, x ∈ F.space n ∧ D l x = y} := by
  unfold Layers.nextSpace
  refine sup_le_sup le_rfl (Submodule.span_mono ?_)
  rintro y ⟨a, x, hx, h⟩
  exact ⟨e a, x, hx, by rw [← ha a]; exact h⟩

end BMSZ.AC.Rees
