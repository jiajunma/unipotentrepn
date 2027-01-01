import CombUnipotent.CountingProof.HOneCosSystem
import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace
import CombUnipotent.JInduction.JProjectConstant

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical

variable {H G C U Z V : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup V] [Module ℂ V]

/-- The full group sum is the subgroup order times the coset sum. -/
theorem full_action_sum_cosets [Fintype G] [Fintype H] [Fintype C] (φ : H →* G) (e : C × H ≃ G) (he : ∀ c h, e (c,h) = e (c,1) * φ h) (D : Representation ℂ G V) (v : V) (hv : ∀ h, D (φ h) v = v) : (∑ g : G, D g v) = (Fintype.card H : ℂ) • (∑ c : C, D (e (c,1)) v) := by
  calc
    (∑ g : G, D g v) = ∑ x : C × H, D (e x) v :=
      (e.sum_comp (fun g : G => D g v)).symm
    _ = ∑ c : C, ∑ h : H, D (e (c, h)) v := by
      rw [Fintype.sum_prod_type]
    _ = ∑ c : C, ∑ h : H, D (e (c, 1)) v := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro h _
      exact subgroup_constant_translate φ e he D v hv c h
    _ = ∑ c : C, (Fintype.card H : ℂ) • D (e (c, 1)) v := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    _ = (Fintype.card H : ℂ) • ∑ c : C, D (e (c, 1)) v := by
      rw [Finset.smul_sum]

end BMSZ.Counting.JInduction
