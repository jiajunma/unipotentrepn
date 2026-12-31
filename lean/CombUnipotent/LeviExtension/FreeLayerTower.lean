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

/-- An invertible scalar defines a compatible algebra on the specialization ring. -/
theorem generic_tower (r : A) (hu : IsUnit (algebraMap A B r)) :
    letI : Algebra (Localization.Away r) B := (IsLocalization.Away.lift (S := Localization.Away r) (g := algebraMap A B) r hu).toAlgebra; IsScalarTower A (Localization.Away r) B := by
  letI : Algebra (Localization.Away r) B :=
    (IsLocalization.Away.lift (S := Localization.Away r) (g := algebraMap A B) r hu).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro a
  exact (IsLocalization.Away.lift_eq (S := Localization.Away r) (g := algebraMap A B) r hu a).symm

end BMSZ.Theory.LeviExtension.Effective
