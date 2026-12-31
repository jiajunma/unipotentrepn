import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import CombUnipotent.LeviExtension.FreeLayerRing
import CombUnipotent.LeviExtension.FreeLayerChart

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- Spread a given generic tensor basis with its index set unchanged. -/
theorem generic_tensor [IsDomain A] [Module.FinitePresentation A M] (d : ℕ) (b : Basis (Fin d) (FractionRing A) ((FractionRing A) ⊗[A] M)) : ∃ r : A, r ≠ 0 ∧ Nonempty (Basis (Fin d) (Localization.Away r) ((Localization.Away r) ⊗[A] M)) := by
  have b' : Basis (Fin d) (FractionRing A)
      (LocalizedModule (nonZeroDivisors A) M) :=
    b.map (LocalizedModule.equivTensorProduct (nonZeroDivisors A) M).symm
  obtain ⟨r, hr, ⟨b_r⟩⟩ := generic_ring (A := A) (M := M) d b'
  exact ⟨r, hr, generic_chart (A := A) (M := M) r d b_r⟩

end BMSZ.Theory.LeviExtension.Effective
