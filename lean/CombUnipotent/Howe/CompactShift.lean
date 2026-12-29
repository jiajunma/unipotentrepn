import CombUnipotent.Howe.CompactAlgebra
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Approximating real compact matrices by invertible matrices

Real scalar shifts preserve the commutation relations and fail to be
invertible at only finitely many parameters. This works in every
topological vector space realization of the real matrix algebra.
-/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem dense_regular_shifts (a : End ℂ V) :
    Dense {t : ℝ | Function.Injective (a - t • (1 : End ℂ V))} := by
  have hf : (Complex.ofReal ⁻¹' {μ | a.HasEigenvalue μ}).Finite :=
    a.finite_hasEigenvalue.preimage Complex.ofReal_injective.injOn
  refine (hf.countable.dense_compl ℝ).mono ?_
  intro t ht
  apply (injective_iff_map_eq_zero (a - t • (1 : End ℂ V))).mpr
  intro v hv
  by_contra hn
  apply ht
  refine End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.mpr ⟨?_, hn⟩)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero] at hv
  simpa using hv

variable (C : ClassicalSpace V)

def compactIdentity : C.compactMatrices := ⟨1, C.compactMatrices_one⟩

theorem compact_injective_dense [TopologicalSpace C.compactMatrices]
    [IsTopologicalAddGroup C.compactMatrices] [ContinuousSMul ℝ C.compactMatrices] :
    Dense {a : C.compactMatrices | Function.Injective a.val} := by
  intro a
  let f : ℝ → C.compactMatrices := fun t ↦ a - t • C.compactIdentity
  have h : Continuous f := continuous_const.sub (continuous_id.smul continuous_const)
  have e : f 0 = a := by simp [f]
  rw [← e]
  exact closure_mono (Set.image_subset_iff.mpr (fun _ ht ↦ ht))
    (mem_closure_image h.continuousAt (dense_regular_shifts a.val 0))

end BMSZ.ClassicalSpace
