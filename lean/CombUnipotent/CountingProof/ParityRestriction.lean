import CombUnipotent.CountingProof.StringSubmodules
import CombUnipotent.CountingProof.DualModels

/-! # Stability and the three bracket identities on a parity summand
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Neutral
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem parity_stable (A : BMSZ.Counting.Neutral.Triple V) (p : ℕ) :
  BMSZ.Counting.Neutral.Stable A (BMSZ.Counting.Neutral.paritySum A p) := by
  have hE : paritySum A p ≤ (paritySum A p).comap A.E := by
    conv_lhs => unfold paritySum
    refine iSup_le fun U => iSup_le fun h => iSup_le fun hp => ?_
    intro x hx
    change A.E x ∈ paritySum A p
    have hU : U ≤ paritySum A p :=
      le_iSup_of_le U (le_iSup_of_le h (le_iSup_of_le hp le_rfl))
    exact hU (h.raise x hx)
  have hF : paritySum A p ≤ (paritySum A p).comap A.F := by
    conv_lhs => unfold paritySum
    refine iSup_le fun U => iSup_le fun h => iSup_le fun hp => ?_
    intro x hx
    change A.F x ∈ paritySum A p
    have hU : U ≤ paritySum A p :=
      le_iSup_of_le U (le_iSup_of_le h (le_iSup_of_le hp le_rfl))
    exact hU (h.lower x hx)
  constructor
  · intro x hx
    exact hE hx
  · intro x hx
    exact hF hx

theorem skew_restrict (B : LinearMap.BilinForm ℂ V) (U : Submodule ℂ V) (H : End ℂ V) (hH : B.IsSkewAdjoint H) (h : ∀ x ∈ U, H x ∈ U) :
  (B.restrict U).IsSkewAdjoint (H.restrict h) := by
  exact fun u v ↦ hH u.val v.val

theorem restricted_bracket (U : Submodule ℂ V) (H E F : End ℂ V) (hH : ∀ x ∈ U, H x ∈ U) (hE : ∀ x ∈ U, E x ∈ U) (hF : ∀ x ∈ U, F x ∈ U) (h : ∀ x : V, E (F x) - F (E x) = H x) :
  ⁅E.restrict hE, F.restrict hF⁆ = H.restrict hH := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact h x.val

theorem restricted_weight (U : Submodule ℂ V) (H E : End ℂ V) (hH : ∀ x ∈ U, H x ∈ U) (hE : ∀ x ∈ U, E x ∈ U) (c : ℂ) (h : ∀ x : V, H (E x) - E (H x) = c • E x) :
  ⁅H.restrict hH, E.restrict hE⁆ = c • E.restrict hE := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact h x.val

end BMSZ.Counting.DualGroup
