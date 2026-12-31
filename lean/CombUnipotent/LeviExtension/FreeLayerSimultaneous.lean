import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import CombUnipotent.LeviExtension.FreeLayerUniform
import CombUnipotent.LeviExtension.FreeLayerPoint

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- Spread the actual generic ranks of all finitely presented layers at once. -/
theorem generic_simultaneous [IsDomain A] (P : Fin n → Type) [∀ j, AddCommGroup (P j)] [∀ j, Module A (P j)] [∀ j, Module.FinitePresentation A (P j)] :
    ∃ r : A, r ≠ 0 ∧ ∀ j, Nonempty (Basis (Fin (finrank (FractionRing A) ((FractionRing A) ⊗[A] (P j)))) (Localization.Away r) ((Localization.Away r) ⊗[A] (P j))) := by
  refine generic_uniform (A := A) P
    (fun j => finrank (FractionRing A) ((FractionRing A) ⊗[A] (P j))) ?_
  intro j
  exact generic_point (A := A) (M := P j)

end BMSZ.Theory.LeviExtension.Effective
