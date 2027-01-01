import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- The full group sum is fixed. -/
theorem full_action_sum_fixed [Fintype G] (D : Representation ℂ G V) (v : V) (k : G) : D k (∑ g : G, D g v) = ∑ g : G, D g v := by
  rw [map_sum]
  calc
    ∑ g : G, D k (D g v) = ∑ g : G, D (k * g) v := by
      refine Finset.sum_congr rfl ?_
      intro g hg
      change (D k * D g) v = D (k * g) v
      rw [map_mul]
    _ = ∑ g : G, D g v := by
      apply Fintype.sum_equiv (Equiv.mulLeft k)
      intro g
      rfl

end BMSZ.Counting.JInduction
