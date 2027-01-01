import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.JInduction.JProjectTranslate
import CombUnipotent.JInduction.JProjectCount
import CombUnipotent.JInduction.JProjectSize

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- The coset sum of translates of a subgroup-fixed vector is invariant. -/
theorem coset_action_sum_fixed [Fintype G] [Fintype H] [Fintype C] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (D : Representation ℂ G V) (v : V) (hv : ∀ h, D (φ h) v = v) (k : G) : D k (∑ c : C, D (e (c,1)) v) = (∑ c : C, D (e (c,1)) v) := by
  have h := full_action_sum_fixed D v k
  rw [full_action_sum_cosets φ e he D v hv] at h
  rw [map_smul] at h
  have ha : (Fintype.card H : ℂ) ≠ 0 := subgroup_order_ne_zero H
  have h' := congrArg (fun x : V => (Fintype.card H : ℂ)⁻¹ • x) h
  simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using h'

end BMSZ.Counting.JInduction
