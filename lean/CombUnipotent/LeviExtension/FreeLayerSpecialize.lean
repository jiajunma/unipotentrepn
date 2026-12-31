import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Free
import CombUnipotent.LeviExtension.FreeLayerTower
import CombUnipotent.LeviExtension.FreeLayerBase

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Classical

variable {A B M : Type} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] {n : ℕ}

/-- Specialize a basis on a principal open at any algebra inverting its denominator. -/
theorem generic_specialize (r : A) (d : ℕ)
    (b : Basis (Fin d) (Localization.Away r) ((Localization.Away r) ⊗[A] M))
    (hu : IsUnit (algebraMap A B r)) :
    Nonempty (Basis (Fin d) B (B ⊗[A] M)) := by
  letI : Algebra (Localization.Away r) B :=
    (IsLocalization.Away.lift (S := Localization.Away r)
      (g := algebraMap A B) r hu).toAlgebra
  haveI : IsScalarTower A (Localization.Away r) B :=
    generic_tower (B := B) r hu
  exact generic_base (A := A) (C := Localization.Away r) (B := B) (M := M) d b

end BMSZ.Theory.LeviExtension.Effective
