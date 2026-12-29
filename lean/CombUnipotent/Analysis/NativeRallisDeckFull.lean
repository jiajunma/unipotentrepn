import CombUnipotent.Analysis.NativeRallisDeckTensor
import CombUnipotent.Analysis.NativeRallisDeckQuotients

/-! # Equivalence of full smooth lifts under genuine projection -/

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

variable {A S : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] (π : A.G →* (E →L[ℂ] E))
  (γ : UnitaryCharacter A.G)

theorem full_equiv (hγ : TrivialOnKernel γ) :
    let N := differences P.ω (γ.twist π)
    let R := differences P.ω (γ.twist (action P.source π))
    ∃ f : (_ ⧸ N) ≃L[ℂ] (_ ⧸ R),
      (∀ x, f (N.mkQL x) = R.mkQL (along P.dim (project π) x)) ∧
      (∀ y, f.symm (R.mkQL y) = N.mkQL (along P.dim (inc π) y)) ∧
      ∀ g v, f (full P.ω (γ.twist π) g v) =
        full P.ω (γ.twist (action P.source π)) g (f v) := by
  intro N R
  obtain ⟨f,hf,hp⟩ := P.full_map (ρ := γ.twist π) (π := γ.twist (action P.source π))
    (project π) (twist_project π γ P.source)
  obtain ⟨g,_,hi⟩ := P.full_map (ρ := γ.twist (action P.source π)) (π := γ.twist π)
    (inc π) (fun _ _ ↦ rfl)
  have h := quotient_inverse N.mkQL R.mkQL N.mkQ_surjective R.mkQ_surjective
    (along P.dim (project π)) (along P.dim (inc π)) f g hp hi
    (quotient_tensor P π γ hγ) (fun y ↦ congrArg R.mkQL (section_tensor π P.source _ y))
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap f g
    (ContinuousLinearMap.ext h.2) (ContinuousLinearMap.ext h.1),hp,hi,hf⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
