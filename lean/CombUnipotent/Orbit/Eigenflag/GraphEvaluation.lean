import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Evaluating the scalar algebra on a factor -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- A coordinate of the product comparison defines an algebra homomorphism on the original coefficients. -/
theorem graph_coordinate_hom {R A K : Type*} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    {ι : Type*} (e : K ⊗[R] A ≃ₐ[K] (ι → K)) (i : ι) :
  ∃ χ : A →ₐ[R] K, ∀ a, χ a = e (1 ⊗ₜ[R] a) i := by
  refine ⟨(((Pi.evalAlgHom K (fun _ : ι ↦ K) i).comp e.toAlgHom).restrictScalars R).comp Algebra.TensorProduct.includeRight, ?_⟩
  intro a
  first | rfl | (simp; done)

end BMSZ.Orbit.Eigenflag
