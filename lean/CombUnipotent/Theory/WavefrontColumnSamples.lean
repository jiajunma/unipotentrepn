import CombUnipotent.Theory.WavefrontColumnTranslations
import CombUnipotent.Theory.WavefrontColumnPointwise

/-! # Finite translation profiles of compact double averages -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis.OpenCell Analysis.QuotientDual
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

theorem translate_profiles {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {κ : H → ℂ} (hc : Continuous κ) (hf : FiniteKernel κ) :
    FiniteProfiles (fun a z ↦ κ (z*a)) := by
  refine ⟨Kernels.span κ,hf,?_,Kernels.translate κ⟩
  intro f h
  induction h using Submodule.span_induction with
  | mem f h => obtain ⟨a,rfl⟩ := h; exact hc.comp (continuous_id.mul continuous_const)
  | zero => exact continuous_const
  | add _ _ _ _ h g => exact h.add g
  | smul _ _ _ h => exact continuous_const.smul h

theorem of_samples {K X : Type} [TopologicalSpace K] {F : X → K → ℂ}
    {J : Type} [Fintype J] (b : J → K → ℂ) (hc : ∀ i, Continuous (b i)) (c : J → X → ℂ)
    (h : ∀ x k, F x k = ∑ i, b i k * c i x) :
    FiniteProfiles F := by
  let Z := Submodule.span ℂ (Set.range b)
  refine ⟨Z,FiniteDimensional.span_of_finite ℂ (Set.finite_range b),?_,?_⟩
  · intro f hf
    induction hf using Submodule.span_induction with
    | mem f h => obtain ⟨i,rfl⟩ := h; exact hc i
    | zero => exact continuous_const
    | add _ _ _ _ h g => exact h.add g
    | smul _ _ _ h => exact continuous_const.smul h
  intro x
  have he : F x = ∑ i, c i x • b i := by
    funext k
    simp only [h,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Z.sum_mem fun i _ ↦ Z.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
