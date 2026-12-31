import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import CombUnipotent.LeviExtension.FreeLayerTensor

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- The dimension of the generic fibre gives the rank on a nonempty principal open. -/
theorem generic_point [IsDomain A] [Module.FinitePresentation A M] : ∃ r : A, r ≠ 0 ∧ Nonempty (Basis (Fin (finrank (FractionRing A) ((FractionRing A) ⊗[A] M))) (Localization.Away r) ((Localization.Away r) ⊗[A] M)) := by
  exact generic_tensor (A := A) (M := M)
    (finrank (FractionRing A) ((FractionRing A) ⊗[A] M))
    (Module.finBasis (FractionRing A) ((FractionRing A) ⊗[A] M))

end BMSZ.Theory.LeviExtension.Effective
