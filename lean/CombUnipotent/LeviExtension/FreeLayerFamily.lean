import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import CombUnipotent.LeviExtension.FreeLayerSpecialize

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- Transport the bases of all layers to any point of a common principal open. -/
theorem generic_family (P : Fin n → Type) [∀ j, AddCommGroup (P j)] [∀ j, Module A (P j)] (d : Fin n → ℕ) (r : A) (hb : ∀ j, Nonempty (Basis (Fin (d j)) (Localization.Away r) ((Localization.Away r) ⊗[A] (P j)))) (hu : IsUnit (algebraMap A B r)) : ∀ j, Nonempty (Basis (Fin (d j)) B (B ⊗[A] (P j))) := by
  intro j
  obtain ⟨b⟩ := hb j
  exact generic_specialize (A := A) (B := B) (M := P j) r (d j) b hu

end BMSZ.Theory.LeviExtension.Effective
