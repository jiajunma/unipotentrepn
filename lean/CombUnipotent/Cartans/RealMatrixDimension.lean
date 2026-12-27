import CombUnipotent.Cartans.RealMatrixToral

/-! # The dimension of the complex span equals the real rank for a faithful family -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {U : Type} [AddCommGroup U] [Module ℝ U] {C : ClassicalSpace V}

namespace Toral
variable (F : Toral C U)

theorem op_zero : F.op 0 = 0 := by
  have h := F.smul 0 0
  simpa using h

theorem op_sum {I : Type} (s : Finset I) (f : I → U) :
    F.op (∑ i ∈ s, f i) = ∑ i ∈ s, F.op (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [F.op_zero]
  | @insert a s h ih => rw [sum_insert h,sum_insert h,F.add,ih]

theorem disjoint (u v : U) (h : F.op u + Complex.I • F.op v = 0) :
    F.op u = 0 ∧ F.op v = 0 := by
  have he : F.op u = (-Complex.I) • F.op v := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h
  have hc := congrArg C.sigma he
  rw [(C.sigma_eq_iff _).mpr (F.real _),C.sigma_smul,(C.sigma_eq_iff _).mpr (F.real _),
    map_neg,Complex.conj_I,neg_neg] at hc
  have hv : F.op v = 0 := by
    by_contra hn
    have hn' := smul_left_injective ℂ hn (hc.symm.trans he)
    exact Complex.I_ne_zero (neg_eq_self.mp hn'.symm)
  exact ⟨by rw [he,hv,smul_zero],hv⟩

variable {I : Type} [Fintype I] (b : Basis I ℝ U)

theorem relation (z : I → ℂ) :
    (∑ i, z i • F.op (b i)) =
      F.op (∑ i, (z i).re • b i) + Complex.I • F.op (∑ i, (z i).im • b i) := by
  rw [F.op_sum,F.op_sum,smul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [F.smul,F.smul,smul_smul,← add_smul,mul_comm Complex.I,Complex.re_add_im]

theorem independent_basis (hf : Function.Injective F.op) :
    LinearIndependent ℂ (fun i ↦ F.op (b i)) := by
  rw [Fintype.linearIndependent_iff]
  intro z hz i
  rw [F.relation b z] at hz
  obtain ⟨hr,hi⟩ := F.disjoint _ _ hz
  rw [← F.op_zero] at hr hi
  exact Complex.ext ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ (hf hr) i)
    ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ (hf hi) i)

theorem span_basis :
    Submodule.span ℂ (Set.range (fun i ↦ F.op (b i))) = F.complexification := by
  apply le_antisymm
  · exact Submodule.span_mono (Set.range_comp_subset_range b F.op)
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  rw [← b.sum_repr u,F.op_sum]
  apply Submodule.sum_mem
  intro i _
  rw [F.smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem rank [FiniteDimensional ℝ U] (hf : Function.Injective F.op) :
    finrank ℂ F.complexification = finrank ℝ U := by
  let b := Module.finBasis ℝ U
  rw [← F.span_basis b,finrank_span_eq_card (F.independent_basis b hf),Fintype.card_fin]
end Toral

end BMSZ.Counting.RealMatrix.Regular
