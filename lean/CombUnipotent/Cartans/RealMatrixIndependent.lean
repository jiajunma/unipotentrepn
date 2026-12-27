import CombUnipotent.Cartans.RealMatrixWeightSpan

/-! # An independent set of natural weights of the rank of the toral algebra -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

variable {U : Type} [AddCommGroup U] [Module ℝ U] {C : ClassicalSpace V}

namespace Toral
variable (F : Toral C U)

def evaluation (S : Set F.Dual) : F.complexification →ₗ[ℂ] (S → ℂ) where
  toFun A f := f.val A
  map_add' A B := by funext f; exact map_add _ _ _
  map_smul' c A := by funext f; exact map_smul _ _ _

theorem evaluation_injective (S : Set F.Dual)
    (hS : Submodule.span ℂ S = Submodule.span ℂ F.weights) :
    Function.Injective (F.evaluation S) := by
  refine (injective_iff_map_eq_zero _).mpr fun A hA ↦ F.separates A ?_
  intro f hf
  have hs : f ∈ Submodule.span ℂ S := by rw [hS]; exact Submodule.subset_span hf
  clear hf
  induction hs using Submodule.span_induction with
  | mem f h => exact congrFun hA ⟨f,h⟩
  | zero => rfl
  | add f g _ _ h k => exact (LinearMap.add_apply f g A).trans (by rw [h,k,add_zero])
  | smul c f _ h => exact (LinearMap.smul_apply c f A).trans (by rw [h,smul_zero])

theorem independent :
    ∃ S : Set F.Dual, S ⊆ F.weights ∧
      LinearIndependent ℂ (Subtype.val : S → F.Dual) ∧
      Nat.card S = finrank ℂ F.complexification := by
  obtain ⟨S,hs,ht,hl⟩ := exists_linearIndependent ℂ F.weights
  let _ : Finite S := hl.finite
  let _ := Fintype.ofFinite S
  refine ⟨S,hs,hl,?_⟩
  have hn := LinearMap.finrank_le_finrank_of_injective (F.evaluation_injective S ht)
  have hu := hl.fintype_card_le_finrank
  rw [Module.finrank_pi] at hn
  rw [show finrank ℂ F.Dual = finrank ℂ F.complexification from Subspace.dual_finrank_eq] at hu
  rw [Nat.card_eq_fintype_card]
  exact hu.antisymm hn

end Toral

end BMSZ.Counting.RealMatrix.Regular
