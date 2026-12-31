import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- The product of finitely many nonzero scalar denominators stays nonzero. -/
theorem generic_nonzero [IsDomain A] (s : Fin n → A) (hs : ∀ j, s j ≠ 0) : (∏ j, s j) ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => hs j)

end BMSZ.Theory.LeviExtension.Effective
