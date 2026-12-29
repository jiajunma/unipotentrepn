import CombUnipotent.Analysis.NativeRallisDeckTensor
import CombUnipotent.Analysis.NativeRallisDeckQuotients

/-! # Continuous sections and pullbacks on completed oscillator tensors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Symplectic Heisenberg Symplectic.Two
open Moment.Cycle.Stabilizer.SquareRoot
open scoped Classical

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {E H F U : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]

variable {l : ℕ} (L : E →L[ℂ] F) (R : H →L[ℂ] U)

theorem along_open (l : ℕ) (s : F →L[ℂ] E) (hs : ∀ y, L (s y) = y) :
    IsOpenMap (along l L) ∧ Function.Surjective (along l L) := by
  have he : (along l L).comp (along l s) = ContinuousLinearMap.id ℂ _ := by
    apply CompletedTensor.ext
    intro y v
    rw [ContinuousLinearMap.comp_apply,along_pure,along_pure,hs]
    rfl
  have h (y) : along l L (along l s y) = y := DFunLike.congr_fun he y
  exact ⟨section_open _ _ h,fun y ↦ ⟨_,h y⟩⟩

theorem along_commutes (D : Model l →L[ℂ] Model l) (x : CompletedTensor E (Model l)) :
    along l L (CompletedTensor.map (ContinuousLinearMap.id ℂ E) D x) =
      CompletedTensor.map (ContinuousLinearMap.id ℂ F) D (along l L x) := by
  have he : (along l L).comp (CompletedTensor.map (ContinuousLinearMap.id ℂ E) D) =
      (CompletedTensor.map (ContinuousLinearMap.id ℂ F) D).comp (along l L) := by
    apply CompletedTensor.ext
    intro y v
    simp only [ContinuousLinearMap.comp_apply,along,CompletedTensor.map_pure,
      ContinuousLinearMap.id_apply]
  exact DFunLike.congr_fun he x

theorem along_pull
    {A : Pairing (CompletedTensor E (Model l)) (CompletedTensor H (Model l))}
    {B : Pairing (CompletedTensor F (Model l)) (CompletedTensor U (Model l))}
    (ha : Continuous fun z : CompletedTensor E (Model l) × CompletedTensor H (Model l) ↦ A z.1 z.2)
    (hb : Continuous fun z : CompletedTensor F (Model l) × CompletedTensor U (Model l) ↦ B z.1 z.2)
    (h : ∀ x u y v, A (pureTensor x u) (pureTensor y v) =
        B (pureTensor (L x) u) (pureTensor (R y) v))
    (a b) : A a b = B (along l L a) (along l R b) := by
  let T := B.compl₁₂ (along l L).toLinearMap (along l R).toLinearMap
  have he : A = T := by
    apply tensor_ext A T ha
      (hb.comp (((along l L).continuous.comp continuous_fst).prodMk
        ((along l R).continuous.comp continuous_snd)))
    intro x u y v
    change A _ _ = B (along l L (pureTensor x u)) (along l R (pureTensor y v))
    rw [along_pure,along_pure,h]
  rw [he]
  rfl

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
