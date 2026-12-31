import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import CombUnipotent.LeviExtension.FreeLayerSimultaneous
import CombUnipotent.LeviExtension.FreeLayerFamily

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- The actual layer ranks specialize on a common nonempty principal open. -/
theorem generic_ranks [IsDomain A] (P : Fin n → Type) [∀ j, AddCommGroup (P j)] [∀ j, Module A (P j)] [∀ j, Module.FinitePresentation A (P j)] :
    ∃ r : A, r ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra A B], IsUnit (algebraMap A B r) → ∀ j, Nonempty (Basis (Fin (finrank (FractionRing A) ((FractionRing A) ⊗[A] (P j)))) B (B ⊗[A] (P j))) := by
  obtain ⟨r, hr, hb⟩ := generic_simultaneous (A := A) P
  refine ⟨r, hr, ?_⟩
  intro B _ _ hu
  exact generic_family (A := A) (B := B) P
    (fun j => finrank (FractionRing A) ((FractionRing A) ⊗[A] (P j))) r hb hu

end BMSZ.Theory.LeviExtension.Effective
