import CombUnipotent.LeviExtension.CharacterTensorFinite
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Finite type passes through the polynomial and tensor factors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

variable {A C : Type} [CommRing A] [CommRing C] [Algebra ℂ A] [Algebra ℂ C]

/-- Finite type passes through the polynomial and tensor factors. -/
theorem pencil_evaluation_finite [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ C] : Algebra.FiniteType ℂ (Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C)) := by
  haveI : Algebra.FiniteType ℂ (A ⊗[ℂ] C) :=
    Algebra.FiniteType.trans (S := A) inferInstance
      (Algebra.FiniteType.baseChange (R := ℂ) (A := C) A)
  haveI : Algebra.FiniteType ℂ (Polynomial ℂ) := inferInstance
  exact Algebra.FiniteType.trans (S := Polynomial ℂ) inferInstance
    (Algebra.FiniteType.baseChange (R := ℂ) (A := A ⊗[ℂ] C) (Polynomial ℂ))

end BMSZ.Theory.LeviExtension.CompactBase
