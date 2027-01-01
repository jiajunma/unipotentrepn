import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.JInduction.JProjectCount
import CombUnipotent.JInduction.JProjectSize

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- The coset sum is independent of compatible representatives. -/
theorem coset_action_sum_independent [Fintype G] [Fintype H] [Fintype C] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (D : Representation ℂ G V) (v : V) (hv : ∀ h, D (φ h) v = v) (e₂ : C × H ≃ G) (he₂ : ∀ c h, e₂ (c,h) = e₂ (c,1) * φ h) :
  (∑ c : C, D (e (c,1)) v) = ∑ c : C, D (e₂ (c,1)) v := by
  have h := (full_action_sum_cosets φ e he D v hv).symm.trans
    (full_action_sum_cosets φ e₂ he₂ D v hv)
  have hc : (Fintype.card H : ℂ) ≠ 0 := subgroup_order_ne_zero H
  have h' := congrArg (fun w : V => (Fintype.card H : ℂ)⁻¹ • w) h
  simpa only [inv_smul_smul₀ hc] using h'

end BMSZ.Counting.JInduction
