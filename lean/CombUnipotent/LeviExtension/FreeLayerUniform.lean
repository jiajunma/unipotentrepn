import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import CombUnipotent.LeviExtension.FreeLayerNonzero
import CombUnipotent.LeviExtension.FreeLayerInvert
import CombUnipotent.LeviExtension.FreeLayerSpecialize

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- Use a single nonzero denominator for a finite family of layer bases. -/
theorem generic_uniform [IsDomain A] (P : Fin n → Type)
    [∀ j, AddCommGroup (P j)] [∀ j, Module A (P j)] (d : Fin n → ℕ)
    (h : ∀ j, ∃ r : A, r ≠ 0 ∧ Nonempty (Basis (Fin (d j)) (Localization.Away r) ((Localization.Away r) ⊗[A] (P j)))) :
    ∃ r : A, r ≠ 0 ∧ ∀ j, Nonempty (Basis (Fin (d j)) (Localization.Away r) ((Localization.Away r) ⊗[A] (P j))) := by
  classical
  let s : Fin n → A := fun j => Classical.choose (h j)
  have hs : ∀ j, s j ≠ 0 := fun j => (Classical.choose_spec (h j)).1
  have hb : ∀ j, Nonempty (Basis (Fin (d j)) (Localization.Away (s j))
      ((Localization.Away (s j)) ⊗[A] (P j))) := fun j =>
    (Classical.choose_spec (h j)).2
  refine ⟨∏ j, s j, generic_nonzero s hs, ?_⟩
  intro j
  have hu : IsUnit (algebraMap A (Localization.Away (∏ k, s k)) (∏ k, s k)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hu' : IsUnit (algebraMap A (Localization.Away (∏ k, s k)) (s j)) :=
    generic_invert (B := Localization.Away (∏ k, s k)) s hu j
  obtain ⟨b⟩ := hb j
  exact generic_specialize (B := Localization.Away (∏ k, s k)) (M := P j)
    (s j) (d j) b hu'

end BMSZ.Theory.LeviExtension.Effective
