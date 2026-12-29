import CombUnipotent.Analysis.NativeRallisDeckIntegral
import CombUnipotent.Analysis.NativeRallisCyclesNative
import CombUnipotent.Analysis.NativeOrderPairs

/-! # Both ordinary integrals on the prescribed doubling diagram -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Analysis.Positive Symplectic Heisenberg Symplectic.Two
open Moment.Cycle.Stabilizer.SquareRoot
open MeasureTheory
open scoped Classical

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient StarExact.full_smul StarExact.full_t2

open BMSZ.Theory.GoodIntegral

variable {A S U R : ClassicalGroup} {l m n : ℕ} (D : Diagram S A U R l m n)
  (h : D.Phases) (γ : UnitaryCharacter A.G)
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E]
  [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [PolynormableSpace ℂ H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {μ : ℝ} (I : D.Integrals γ π B μ)
  (J : D.Integrals γ (action h.source π) (pair π σ B) μ)

abbrev First :=
  LiftEquiv (Symplectic.target D.first) (I.I.source.step 1) (J.I.source.step 1)
    (project π) (project σ)

theorem first_comparison (hγ : TrivialOnKernel γ) (b : QuotientDual.Paired π σ B) :
    Nonempty (First D h γ I J) :=
  first_equiv (D.startPair (OscillatorChoice.standard h)) π γ σ B
    (I.I.source.step 1) (J.I.source.step 1) hγ b

abbrev Second (e : First D h γ I J) :=
  LiftEquiv (Symplectic.target D.second) I.I.left J.I.left
    e.left.toContinuousLinearMap e.right.toContinuousLinearMap

theorem second_comparison (e : First D h γ I J) : Nonempty (Second D h γ I J e) := by
  refine radical_equiv _ _ _ _ _
    e.left.symm.toContinuousLinearMap e.right.symm.toContinuousLinearMap
    e.left.apply_symm_apply e.right.apply_symm_apply ?_
  intro x u y v
  rw [I.I.left.formula,J.I.left.formula]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g ↦ ?_
  dsimp only
  rw [I.coefficient,J.coefficient]
  have hval := e.value ((Symplectic.target D.first).onQuotient (I.I.source.step 1) g x) y
  exact congrArg (fun z : ℂ ↦ z * D.second.coeff (1,g) u v)
    (hval.trans (congrArg (fun a ↦ (J.I.source.step 1).form.reduce a (e.right y)) (e.act g x)))

theorem second_equiv (hγ : TrivialOnKernel γ) (b : QuotientDual.Paired π σ B) :
    ∃ e : First D h γ I J, Nonempty (Second D h γ I J e) := by
  obtain ⟨e⟩ := first_comparison D h γ I J hγ b
  exact ⟨e,second_comparison D h γ I J e⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
