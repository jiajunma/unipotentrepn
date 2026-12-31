import CombUnipotent.LeviExtension.WindowSimpleZero
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Off-diagonal entries vanish -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, IsSimpleModule A (V i)]

/-- Off-diagonal entries vanish. -/
theorem window_simple_entry
    (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (u : Module.End A (∀ i, V i)) {i j : ι} (hij : i ≠ j) (v : V i) :
    u (Pi.single i v) j = 0 := by
  let f : V i →ₗ[A] V j :=
    (LinearMap.proj j).comp (u.comp (LinearMap.single A V i))
  have hf : f = 0 := window_simple_zero h hij f
  have hv := congrArg (fun g : V i →ₗ[A] V j => g v) hf
  simpa [f] using hv

end BMSZ.Theory.LeviExtension.CompactBase
