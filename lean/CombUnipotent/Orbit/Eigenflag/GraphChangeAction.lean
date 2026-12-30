import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Transport of a scalar action on a graph -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- Extend the action formula from original coefficients to arbitrary elements of the tensor algebra. -/
theorem graph_change_action {R A K : Type*} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    {ι : Type*} (e : K ⊗[R] A ≃ₐ[K] (ι → K)) (i : ι)
    {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (D : (ι → K) →ₐ[K] End K U) (F : U →ₗ[K] V)
    (hf : ∀ (a : A) (x : U), F (D (e (1 ⊗ₜ[R] a)) x) = e (1 ⊗ₜ[R] a) i • F x)
    (z : K ⊗[R] A) (x : U) :
  F (D (e z) x) = e z i • F x := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    have hc : c ⊗ₜ[R] a = c • ((1 : K) ⊗ₜ[R] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul e, map_smul D, LinearMap.smul_apply, map_smul F,
      hf, Pi.smul_apply, smul_assoc]
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add e, map_add D, LinearMap.add_apply, map_add F,
      ih₁, ih₂, Pi.add_apply, add_smul]

end BMSZ.Orbit.Eigenflag
