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

/-- The translate of a subgroup invariant depends only on the coset. -/
theorem subgroup_constant_translate (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (D : Representation ℂ G V) (v : V) (hv : ∀ h, D (φ h) v = v) (c : C) (h : H) :
    D (e (c,h)) v = D (e (c,1)) v := by
  rw [he c h, map_mul]
  change D (e (c, 1)) (D (φ h) v) = D (e (c, 1)) v
  rw [hv h]

end BMSZ.Counting.JInduction
