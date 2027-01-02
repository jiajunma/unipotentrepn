import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathRestrict
import CombUnipotent.JInduction.JPathMember
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- An equivariant map into one column vanishes on any distinct column. -/
theorem rank_projection_kills [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (hw : w ≠ 0) (hm : m ≠ 0) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) (R : P.IntertwiningMap P) (hR : ∀ x, R x ∈ rankColumn P v) (hne : rankColumn P v ≠ rankColumn P w) : ∀ x ∈ rankColumn P w, R x = 0 := by
  obtain ⟨t, ht⟩ := rank_restriction_scalar P w m hw hm d hd R
  have ht0 : t = 0 := by
    by_contra htn
    have htw : t • w ∈ (rankColumn P v).toSubmodule := by
      have hmem := hR w
      rw [ht w (rank_column_self P w)] at hmem
      exact hmem
    have hw_mem : w ∈ (rankColumn P v).toSubmodule := by
      have hmem := (rankColumn P v).toSubmodule.smul_mem t⁻¹ htw
      have heq : t⁻¹ • (t • w) = w := by
        rw [← mul_smul, inv_mul_cancel₀ htn, one_smul]
      rwa [heq] at hmem
    exact hne (rank_column_eq_of_mem P v ℓ hv hl c hc w hw hw_mem)
  intro x hx
  rw [ht x hx, ht0, zero_smul]

end BMSZ.Counting.JInduction
