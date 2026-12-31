import CombUnipotent.LeviExtension.WindowSimpleCommutes
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The coordinate projection is realized by one scalar on any finite set -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, IsSimpleModule A (V i)]

/-- The coordinate projection is realized by one scalar on any finite set. -/
theorem window_density_projection
    (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j))
    (s : Finset (∀ i, V i)) (j : ι) :
    ∃ a : A, ∀ x ∈ s, a • x = Pi.single j (x j) := by
  classical
  let p : Module.End (Module.End A (∀ i, V i)) (∀ i, V i) :=
    { toFun := fun x => Pi.single j (x j)
      map_add' := by
        intro x y
        simpa using map_add (LinearMap.single A V j) (x j) (y j)
      map_smul' := by
        intro u x
        exact window_simple_commutes h u x j }
  obtain ⟨a, ha⟩ := jacobson_density p s (R := A)
  refine ⟨a, ?_⟩
  intro x hx
  simpa [p] using (ha x hx).symm

end BMSZ.Theory.LeviExtension.CompactBase
