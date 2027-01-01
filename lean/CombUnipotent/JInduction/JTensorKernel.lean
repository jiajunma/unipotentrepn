import CombUnipotent.JInduction.JTensorRange
import CombUnipotent.JInduction.JMatrixKill
import CombUnipotent.JInduction.JMatrixReduce
import CombUnipotent.JInduction.JTensorModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath
open scoped Classical TensorProduct MonoidAlgebra

variable {G H U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The extended tensors are precisely the maps vanishing on the complementary space. -/
theorem biExtension_mem [FiniteDimensional ℂ U] (S : Representation ℂ G Z) (A : Representation ℂ H U) (q : V →ₗ[ℂ] U) (f : U →ₗ[ℂ] V) (hf : q.comp f = LinearMap.id) (L : V →ₗ[ℂ] Z) : L ∈ LinearMap.range (biExtension S A q) ↔ LinearMap.ker q ≤ LinearMap.ker L := by
  rw [biExtension_range S A q, LinearMap.mem_range]
  constructor
  · rintro ⟨T, rfl⟩
    exact matrix_composite_kernel q T
  · intro h
    exact ⟨L.comp f, matrix_kernel_factor q f hf L h⟩

end BMSZ.Counting.JInduction
