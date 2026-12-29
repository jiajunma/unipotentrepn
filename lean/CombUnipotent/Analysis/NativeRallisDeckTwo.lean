import CombUnipotent.Analysis.NativeRallisDeckReading

/-! # Comparison of both measured triples with arbitrary multiplicities -/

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

open BMSZ.Theory.GoodIntegral

theorem separated {A S : ClassicalGroup} (P : SchrödingerPair S A)
    {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (π : A.G →* (E →L[ℂ] E)) :
    T2Space (CompletedTensor E (Model P.dim) ⧸ differences P.ω π) := by
  have : IsClosed (differences P.ω π : Set (CompletedTensor E (Model P.dim))) :=
    relations_closed _
  infer_instance

attribute [local instance] separated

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

variable (hγ : TrivialOnKernel γ) (b : QuotientDual.Paired π σ B)

include b hγ

omit b in
theorem full_classes (C : Associated.{0} S.G) (v : MarkedCycle) :
    C.has (full D.first (γ.twist π)) v ↔
      C.has (full D.first (γ.twist (action h.source π))) v := by
  obtain ⟨e,_,_,he⟩ := full_equiv (D.startPair (OscillatorChoice.standard h)) π γ hγ
  exact class_iff C _ _ e he v

theorem first_reading (C : Associated.{0} S.G) (a : Three) (v : MarkedCycle) :
    Reading C D.first (I.I.source.step 1) (γ.twist π) a v ↔
      Reading C D.first (J.I.source.step 1) (γ.twist (action h.source π)) a v := by
  obtain ⟨e⟩ := first_comparison D h γ I J hγ b
  exact reading_iff.trans ((and_congr (full_classes D h γ hγ C a.full)
    (and_congr_left' (e.classes C a.integral))).trans reading_iff.symm)

theorem second_classes (C : Associated.{0} U.G) (v : MarkedCycle) :
    C.has ((Symplectic.target D.second).onQuotient I.I.left) v ↔
      C.has ((Symplectic.target D.second).onQuotient J.I.left) v := by
  obtain ⟨_,⟨e⟩⟩ := second_equiv D h γ I J hγ b
  exact e.classes C v

theorem second_reading (C : Associated.{0} U.G) (a : Three) (v : MarkedCycle) :
    Reading C D.second I.I.left ((Symplectic.target D.first).onQuotient (I.I.source.step 1)) a v ↔
      Reading C D.second J.I.left ((Symplectic.target D.first).onQuotient (J.I.source.step 1)) a v := by
  obtain ⟨f,⟨e⟩⟩ := second_equiv D h γ I J hγ b
  obtain ⟨g,_,_,hg⟩ := change_full (D.finishPair (OscillatorChoice.standard h)) _ _ f.left f.act
  exact reading_iff.trans ((and_congr (class_iff C _ _ g hg a.full)
    (and_congr_left' (e.classes C a.integral))).trans reading_iff.symm)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
