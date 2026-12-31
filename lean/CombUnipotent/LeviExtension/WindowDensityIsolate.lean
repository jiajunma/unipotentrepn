import CombUnipotent.LeviExtension.WindowDensityAction
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # One scalar isolates the j-th window -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, IsSimpleModule A (V i)]

/-- One scalar isolates the j-th window. -/
theorem window_density_isolate (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j)) (S : ∀ i, Finset (V i)) (j : ι) : ∃ a : A, (∀ v ∈ S j, a • v = v) ∧ ∀ i, i ≠ j → ∀ v ∈ S i, a • v = 0 := by
  classical
  obtain ⟨a, ha⟩ := window_density_action h S j
  refine ⟨a, ?_, ?_⟩
  · intro v hv
    have hv' := congrFun (ha j v hv) j
    simpa using hv'
  · intro i hi v hv
    have hv' := congrFun (ha i v hv) i
    simpa [hi, Ne.symm hi] using hv'

end BMSZ.Theory.LeviExtension.CompactBase
