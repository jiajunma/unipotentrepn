import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import CombUnipotent.LeviExtension.FreeLayerLift

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- Localize a finite basis over the fraction field at a nonzero scalar. -/
theorem generic_ring [IsDomain A] [Module.FinitePresentation A M] (d : ℕ) (b : Basis (Fin d) (FractionRing A) (LocalizedModule (nonZeroDivisors A) M)) : ∃ r : A, r ≠ 0 ∧ Nonempty (Basis (Fin d) (Localization.Away r) (LocalizedModule.Away r M)) := by
  obtain ⟨r, hr, b'⟩ := generic_lift (A := A) (M := M) (nonZeroDivisors A) d b
  exact ⟨r, mem_nonZeroDivisors_iff_ne_zero.mp hr, b'⟩

end BMSZ.Theory.LeviExtension.Effective
