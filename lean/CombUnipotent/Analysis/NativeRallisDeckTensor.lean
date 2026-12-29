import CombUnipotent.Analysis.NativeRallisDeckTwist

/-! # Projection and section on the oscillator tensors -/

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

abbrev along {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] (l : ℕ) (f : E →L[ℂ] F) :=
  CompletedTensor.map f (ContinuousLinearMap.id ℂ (Model l))

theorem along_pure {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    {l : ℕ} (f : E →L[ℂ] F) (x : E) (v : Model l) :
    along l f (pureTensor x v) = pureTensor (f x) v :=
  CompletedTensor.map_pure _ _ _ _

variable {A S : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] (π : A.G →* (E →L[ℂ] E))
  (γ : UnitaryCharacter A.G)

theorem section_tensor (d : A.CoverData) (l : ℕ) (x : CompletedTensor (space π) (Model l)) :
    along l (project π) (along l (inc π) x) = x := by
  have h : (along l (project π)).comp (along l (inc π)) = ContinuousLinearMap.id ℂ _ := by
    apply CompletedTensor.ext
    intro y v
    rw [ContinuousLinearMap.comp_apply,along_pure,along_pure,retract d]
    rfl
  exact DFunLike.congr_fun h x

theorem quotient_tensor (hγ : TrivialOnKernel γ) (x : CompletedTensor E (Model P.dim)) :
    (differences P.ω (γ.twist π)).mkQL
      (along P.dim (inc π) (along P.dim (project π) x)) =
      (differences P.ω (γ.twist π)).mkQL x := by
  let R := differences P.ω (γ.twist π)
  have : IsClosed (R : Set (CompletedTensor E (Model P.dim))) := relations_closed _
  have h : R.mkQL.comp ((along P.dim (inc π)).comp (along P.dim (project π))) = R.mkQL := by
    apply CompletedTensor.ext
    intro y v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,along_pure,along_pure]
    exact full_projection P π γ hγ y v
  exact DFunLike.congr_fun h x

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
