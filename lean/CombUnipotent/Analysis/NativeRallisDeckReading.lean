import CombUnipotent.Analysis.NativeRallisDeckChange

/-! # The two triples are measured on the same pair of integrations -/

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

variable {G H X V : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [MeasurableSpace H] {dg : Measure H}
  {l : ℕ} {Ω : Oscillator (G × H) l} {π : H →* (X →L[ℂ] X)}
  {C : Associated.{0} G} {d : MarkedCycle} {a : Three} {Φ : H → Pairing X V}
  {p : Seminorm ℂ (CompletedTensor X (Model l))} {q : Seminorm ℂ (CompletedTensor V (Model l))}
  {m : ℝ} {I : MatrixIntegral dg Φ (fun h ↦ Ω.coeff (1,h)) p q m}

theorem reading_iff :
    Reading C Ω I π a d ↔
      C.has (full Ω π) a.full ∧ C.has ((Symplectic.target Ω).onQuotient I) a.integral ∧
        a.full ≤ a.alg ∧ a.alg ≤ d := by
  refine ⟨fun h ↦ ⟨h.full,h.integral,h.upper.smooth,h.upper.geometric⟩,?_⟩
  rintro ⟨hf,hi,hs,hg⟩
  refine ⟨hf,hi,C.effective hi,?_,hs,hg⟩
  intro f ho hu he
  have : IsClosed (I.form.ker : Set (CompletedTensor X (Model l))) :=
    Pairing.closed_kernel I.continuous_form
  obtain ⟨v,w,hv,hw,e⟩ := C.exact (r := (Symplectic.target Ω).onQuotient I) hf f ho hu he
  exact ⟨v,C.effective hv,e.trans ((add_comm _ _).trans (congrArg (· + v) (C.unique hw hi)))⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
