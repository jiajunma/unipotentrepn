import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Coordinate expansion with a common denominator -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

/-- A common multiple of every coordinate idempotent gives a simultaneous expansion. -/
theorem scalar_coordinate_expansion {R ι A : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [Module R A] (d : R) (v : A →ₗ[R] (ι → R))
    (b : ι → A) (hb : ∀ i, v (b i) = d • Pi.single i 1) (x : A) :
  v (d • x) = v (∑ i, v x i • b i) := by
  rw [map_smul, map_sum]
  simp_rw [map_smul, hb]
  funext j
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_comm]
  · intro i hi hji
    have hji' : j ≠ i := Ne.symm hji
    simp [Pi.smul_apply, Pi.single_apply, smul_eq_mul, hji, hji']
  · intro h
    exact (h (Finset.mem_univ j)).elim

end BMSZ.Orbit.Eigenflag
