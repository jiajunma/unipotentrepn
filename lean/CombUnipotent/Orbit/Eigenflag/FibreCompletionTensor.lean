import Mathlib.RingTheory.Localization.BaseChange

/-! # Restriction of an elementary tensor after completion -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- The intermediate coefficient evaluates at the given graph in the field. -/
theorem fibre_completion_tensor {A K : Type*} [CommRing A] [Field K] [Algebra A K]
    (M : Type*) [AddCommGroup M] [Module A M]
    (B : Type*) [CommRing B] [Algebra A B] [Algebra B K] [IsScalarTower A B K]
    (c : K) (b : B) (x : M) :
  TensorProduct.AlgebraTensorModule.cancelBaseChange A B K K M (c ⊗ₜ[B] (b ⊗ₜ[A] x)) =
        (algebraMap B K b * c) ⊗ₜ[A] x := by
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def b c]

end BMSZ.Orbit.Eigenflag
