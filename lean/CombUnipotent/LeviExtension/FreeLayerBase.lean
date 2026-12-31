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

/-- Extend a basis through a compatible intermediate algebra. -/
theorem generic_base {C : Type} [CommRing C] [Algebra A C] [Algebra C B] [IsScalarTower A C B]
    (d : ℕ) (b : Basis (Fin d) C (C ⊗[A] M)) :
    Nonempty (Basis (Fin d) B (B ⊗[A] M)) := by
  exact ⟨(b.baseChange B).map (TensorProduct.AlgebraTensorModule.cancelBaseChange A C B B M)⟩

end BMSZ.Theory.LeviExtension.Effective
