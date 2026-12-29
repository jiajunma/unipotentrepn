import CombUnipotent.Analysis.NativeRallisDeckAssigned

/-! # The second full lift under a change of the first integral quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Symplectic Heisenberg Symplectic.Two
open Moment.Cycle.Stabilizer.SquareRoot
open MeasureTheory
open BMSZ.Orbit BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

variable {A S : ClassicalGroup} (P : SchrödingerPair S A)
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  (π : A.G →* (E →L[ℂ] E)) (ρ : A.G →* (F →L[ℂ] F)) (e : E ≃L[ℂ] F)

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] in
theorem along_symm (l : ℕ) (x : CompletedTensor E (Model l)) :
    along l e.symm.toContinuousLinearMap (along l e.toContinuousLinearMap x) = x := by
  have h : (along l e.symm.toContinuousLinearMap).comp (along l e.toContinuousLinearMap) =
      ContinuousLinearMap.id ℂ _ := by
    apply CompletedTensor.ext
    intro y u
    rw [ContinuousLinearMap.comp_apply,along_pure,along_pure]
    exact congrArg (fun z ↦ pureTensor z u) (e.symm_apply_apply y)
  exact DFunLike.congr_fun h x

theorem change_full (he : ∀ g x, e (π g x) = ρ g (e x)) :
    let N := differences P.ω π
    let R := differences P.ω ρ
    ∃ f : (_ ⧸ N) ≃L[ℂ] (_ ⧸ R),
      (∀ x, f (N.mkQL x) = R.mkQL (along P.dim e.toContinuousLinearMap x)) ∧
      (∀ y, f.symm (R.mkQL y) = N.mkQL (along P.dim e.symm.toContinuousLinearMap y)) ∧
      ∀ g v, f (full P.ω π g v) = full P.ω ρ g (f v) := by
  intro N R
  have hi (g y) : e.symm (ρ g y) = π g (e.symm y) := by
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  obtain ⟨f,hf,hp⟩ := P.full_map (ρ := π) (π := ρ) e.toContinuousLinearMap he
  obtain ⟨g,_,hs⟩ := P.full_map (ρ := ρ) (π := π) e.symm.toContinuousLinearMap hi
  have h := quotient_inverse N.mkQL R.mkQL N.mkQ_surjective R.mkQ_surjective
    (along P.dim e.toContinuousLinearMap) (along P.dim e.symm.toContinuousLinearMap) f g hp hs
    (fun x ↦ congrArg N.mkQL (along_symm e _ x)) (fun y ↦ congrArg R.mkQL (along_symm e.symm _ y))
  exact ⟨ContinuousLinearEquiv.ofContinuousLinearMap f g
    (ContinuousLinearMap.ext h.2) (ContinuousLinearMap.ext h.1),hp,hs,hf⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
