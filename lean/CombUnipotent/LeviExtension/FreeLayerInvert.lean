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

/-- Inverting the product inverts each individual denominator. -/
theorem generic_invert (s : Fin n → A) (hu : IsUnit (algebraMap A B (∏ j, s j))) : ∀ j, IsUnit (algebraMap A B (s j)) := by
  intro j
  exact isUnit_of_dvd_unit (map_dvd (algebraMap A B) (Finset.dvd_prod_of_mem s (Finset.mem_univ j))) hu

end BMSZ.Theory.LeviExtension.Effective
