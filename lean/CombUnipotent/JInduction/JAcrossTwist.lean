import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation
import CombUnipotent.JInduction.First
import CombUnipotent.JInduction.Passage
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Relation
open scoped Classical MonoidAlgebra
variable {H G V I : Type} [Group H] [Group G]
  [AddCommGroup V] [Module ℂ V]

/-- Moving to a new inverse label along a right edge amounts to a scalar and an integral action. -/
theorem integral_label_twist (K : Subgroup G) (P : Representation ℂ G V) (j k : G) (v w : V) (h : j⁻¹ * k ∈ K) (hp : ∃ t : ℂ, w = t • v) : ∃ a : K, ∃ t : ℂ, P k⁻¹ w = t • (P.comp K.subtype) a (P j⁻¹ v) := by
  obtain ⟨t, rfl⟩ := hp
  have ha : k⁻¹ * j ∈ K := by
    simpa only [mul_inv_rev, inv_inv] using K.inv_mem h
  let a : K := ⟨k⁻¹ * j, ha⟩
  have hact : (P.comp K.subtype) a (P j⁻¹ v) = P k⁻¹ v := by
    change P (k⁻¹ * j) (P j⁻¹ v) = P k⁻¹ v
    have hmul : P (k⁻¹ * j) * P j⁻¹ = P k⁻¹ := by
      rw [← map_mul]
      simp [mul_assoc]
    calc
      P (k⁻¹ * j) (P j⁻¹ v) = (P (k⁻¹ * j) * P j⁻¹) v := rfl
      _ = P k⁻¹ v := by rw [hmul]
  refine ⟨a, t, ?_⟩
  rw [map_smul, hact]

end BMSZ.Counting.JInduction
