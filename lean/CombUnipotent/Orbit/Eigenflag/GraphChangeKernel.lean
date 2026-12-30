import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Pi

/-! # Descent through the other coordinate factors -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- The complement of the selected idempotent acts by zero on the target. -/
theorem graph_change_kernel {K ι U V : Type*} [Field K] [DecidableEq ι] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (i : ι)
    (D : (ι → K) →ₐ[K] End K U) (F : U →ₗ[K] V)
    (hf : ∀ (a : ι → K) (x : U), F (D a x) = a i • F x) :
  LinearMap.range (1 - D (Pi.single i 1)) ≤ LinearMap.ker F := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    map_sub, hf, Pi.single_eq_same, one_smul, sub_self]

end BMSZ.Orbit.Eigenflag
