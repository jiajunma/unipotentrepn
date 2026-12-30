import CombUnipotent.LeviExtension.LeviPointGenerators
import Mathlib.Algebra.Algebra.Tower

/-! # Expressing the point relations by separate linear images -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

variable {I B M U : Type} [CommRing B] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
    [AddCommGroup U] [Module ℂ U]

/-- In an arbitrary module the products by the ideal of a family of
scalars are exactly the sum of the ranges of the individual multipliers.
The index set need not be finite or nonempty. -/
theorem point_range (b : I → B) :
    ((Ideal.span (Set.range b)) • (⊤ : Submodule B M)).restrictScalars ℂ =
      ⨆ i, LinearMap.range (Algebra.lsmul ℂ ℂ M (b i)) := by
  let W := ⨆ i, LinearMap.range (Algebra.lsmul ℂ ℂ M (b i))
  apply le_antisymm
  · have gen (a : B) (ha : a ∈ Ideal.span (Set.range b)) : ∀ x : M, a • x ∈ W := by
      induction ha using Submodule.span_induction with
      | mem a h =>
        obtain ⟨i, rfl⟩ := h
        intro x
        exact (le_iSup (fun j ↦ LinearMap.range (Algebra.lsmul ℂ ℂ M (b j))) i)
          (show b i • x ∈ LinearMap.range (Algebra.lsmul ℂ ℂ M (b i)) from ⟨x, rfl⟩)
      | zero => exact fun x ↦ by rw [zero_smul]; exact W.zero_mem
      | add a c _ _ pa pc =>
        intro x
        rw [add_smul]
        exact W.add_mem (pa x) (pc x)
      | smul c a _ pa =>
        intro x
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact pa _
    intro x hx
    rw [Submodule.restrictScalars_mem] at hx
    exact Submodule.smul_induction_on (p := fun x ↦ x ∈ W) hx
      (fun a ha y _ ↦ gen a ha y) (fun _ _ ↦ W.add_mem)
  · refine iSup_le fun i ↦ ?_
    rintro _ ⟨x, rfl⟩
    rw [Submodule.restrictScalars_mem]
    change b i • x ∈ Ideal.span (Set.range b) • (⊤ : Submodule B M)
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_range_self i)) Submodule.mem_top

end BMSZ.Theory.LeviExtension.CompactBase
