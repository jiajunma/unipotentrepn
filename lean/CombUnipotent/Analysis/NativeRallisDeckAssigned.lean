import CombUnipotent.Analysis.NativeRallisDeckIterated

/-! # Transport of actual marked classes at both ordinary integrals -/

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

theorem class_iff {G X Y : Type} [Group G]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]
    (C : Associated.{0} G) (π : G →* (X →L[ℂ] X)) (ρ : G →* (Y →L[ℂ] Y))
    (e : X ≃L[ℂ] Y) (he : ∀ g x, e (π g x) = ρ g (e x)) (v : MarkedCycle) :
    C.has π v ↔ C.has ρ v := by
  refine ⟨fun h ↦ Associated.via h e he,fun h ↦ Associated.via h e.symm ?_⟩
  intro g y
  apply e.injective
  rw [e.apply_symm_apply,he,e.apply_symm_apply]

variable {E H F U : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]

variable {G D : Type} [Group G] [MeasurableSpace D] {dg : Measure D}
  {l : ℕ} {B : D → Pairing (Model l) (Model l)} (T : Positive.Target G B)
  {A : D → Pairing E H} {C : D → Pairing F U}
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor H (Model l))}
  {p' : Seminorm ℂ (CompletedTensor F (Model l))}
  {q' : Seminorm ℂ (CompletedTensor U (Model l))} {m n : ℝ}
  (I : MatrixIntegral dg A B p q m) (J : MatrixIntegral dg C B p' q' n)
  (L : E →L[ℂ] F) (R : H →L[ℂ] U)

variable {T I J L R}

theorem LiftEquiv.classes (e : LiftEquiv T I J L R) (C : Associated.{0} G) (v : MarkedCycle) :
    C.has (T.onQuotient I) v ↔ C.has (T.onQuotient J) v := by
  have : IsClosed (I.form.ker : Set (CompletedTensor E (Model l))) :=
    Pairing.closed_kernel I.continuous_form
  have : IsClosed (J.form.ker : Set (CompletedTensor F (Model l))) :=
    Pairing.closed_kernel J.continuous_form
  exact class_iff C _ _ e.left e.act v

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
