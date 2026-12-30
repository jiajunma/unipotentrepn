import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # A finite module on a finite transverse chart -/

namespace BMSZ.Orbit.Eigenflag
open scoped TensorProduct

/-- Extend the affine module to the chart first, then use finiteness of
the chart over the transverse base. Neither map needs to be flat. -/
theorem affine_tensor_finite (R B : Type*) {A : Type*} (P : Type*)
    [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra A B]
    [AddCommGroup P] [Module A P] [Module.Finite R B] [Module.Finite A P] :
    Module.Finite R (B ⊗[A] P) :=
  Module.Finite.trans B _

end BMSZ.Orbit.Eigenflag
