import CombUnipotent.LeviExtension.WindowAlgebraOne
import CombUnipotent.LeviExtension.WindowAlgebraMultiply
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # The multiplicative window with unit spans the top submodule -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {A : Type} [Ring A] [Algebra ℂ A] (P : Set A)

/-- The multiplicative window with unit spans the top submodule. -/
theorem window_algebra_span (hm : ∀ a b : A, a ∈ P → b ∈ P → a * b ∈ P) (h : (1 : A) ∈ P) (S : Set A) (hs : S ⊆ P) (hg : Algebra.adjoin ℂ S = ⊤) : Submodule.span ℂ P = ⊤ := by
  refine le_antisymm le_top ?_
  intro a ha
  have ha' : a ∈ Algebra.adjoin ℂ S := by
    rw [hg]
    simp
  refine Algebra.adjoin_induction (motive := fun x _ ↦ x ∈ Submodule.span ℂ P)
    ?_ ?_ ?_ ?_ ha'
  · intro x hx
    exact Submodule.subset_span (hs hx)
  · intro r
    exact window_algebra_one (P := P) h r
  · intro x y hx hy ihx ihy
    exact Submodule.add_mem _ ihx ihy
  · intro x y hx hy ihx ihy
    exact window_algebra_multiply (P := P) hm x ihx y ihy

end BMSZ.Theory.LeviExtension.CompactBase
