import CombUnipotent.LeviExtension.PencilWittZero
import CombUnipotent.Orbit.OrthogonalFamily

/-! # Pointwise nilpotency witnesses give nilpotency of sumMap -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- Pointwise nilpotency witnesses give nilpotency of sumMap. -/
theorem pencil_witt_residual [Fintype ι] (N : ∀ i, End ℂ (W i)) (h : ∀ i, IsNilpotent (N i)) : IsNilpotent (sumMap N) := by
  classical
  have h' : ∀ i, ∃ n : ℕ, N i ^ n = 0 := fun i => h i
  choose n hn using h'
  exact ⟨∑ i, n i, pencil_witt_zero N n hn⟩

end BMSZ.Theory.LeviExtension.Effective
