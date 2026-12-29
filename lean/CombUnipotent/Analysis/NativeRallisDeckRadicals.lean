import CombUnipotent.Analysis.NativeRallisDeckTransport
import CombUnipotent.Analysis.DoubleRadical

/-! # Comparison of both radical quotients of an oscillator integral -/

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

/-- The maps on the two radical quotients are fixed on all representatives.
They preserve the reduced pairing and both group actions. -/
structure LiftEquiv where
  left : (_ ⧸ I.form.ker) ≃L[ℂ] (_ ⧸ J.form.ker)
  right : (_ ⧸ I.form.flip.ker) ≃L[ℂ] (_ ⧸ J.form.flip.ker)
  on_left : ∀ x, left (I.form.ker.mkQ x) = J.form.ker.mkQ (along l L x)
  on_right : ∀ y, right (I.form.flip.ker.mkQ y) = J.form.flip.ker.mkQ (along l R y)
  value : ∀ x y, I.form.reduce x y = J.form.reduce (left x) (right y)
  act : ∀ g x, left (T.onQuotient I g x) = T.onQuotient J g (left x)
  dual : ∀ g y, right (T.onRight I g y) = T.onRight J g (right y)

theorem radical_equiv
    (s : F →L[ℂ] E) (t : U →L[ℂ] H) (hs : ∀ y, L (s y) = y) (ht : ∀ y, R (t y) = y)
    (h : ∀ x u y v, I.form (pureTensor x u) (pureTensor y v) =
      J.form (pureTensor (L x) u) (pureTensor (R y) v)) :
    Nonempty (LiftEquiv T I J L R) := by
  have he := along_pull L R I.continuous_form J.continuous_form h
  obtain ⟨ho,hl⟩ := along_open L l s hs
  obtain ⟨hp,hr⟩ := along_open R l t ht
  obtain ⟨f,hf⟩ := pulled_quotient (S := I.form) (T := J.form)
    he hr.denseRange J.continuous_form ho hl
  obtain ⟨g,hg⟩ := pulled_quotient (S := I.form.flip) (T := J.form.flip)
    (fun x y ↦ he y x) hl.denseRange (J.continuous_form.comp continuous_swap) hp hr
  refine ⟨f,g,hf,hg,?_,?_,?_⟩
  · exact quotient_value I.form.ker.mkQ I.form.flip.ker.mkQ
      I.form.ker.mkQ_surjective I.form.flip.ker.mkQ_surjective f g
      (fun x ↦ J.form.ker.mkQ (along l L x)) (fun y ↦ J.form.flip.ker.mkQ (along l R y)) hf hg
      (fun a b ↦ I.form.reduce a b) (fun a b ↦ J.form.reduce a b) he
  · intro a
    exact quotient_intertwines I.form.ker.mkQ J.form.ker.mkQ I.form.ker.mkQ_surjective
      (along l L) f hf (T.onTensor E a) (T.onTensor F a) (T.onQuotient I a)
      (T.onQuotient J a) (T.onQuotient_mk I a) (T.onQuotient_mk J a) (along_commutes L (T.act a))
  intro a
  exact quotient_intertwines I.form.flip.ker.mkQ J.form.flip.ker.mkQ I.form.flip.ker.mkQ_surjective
    (along l R) g hg _ _ (T.onRight I a) (T.onRight J a) (T.onRight_mk I a)
    (T.onRight_mk J a) (along_commutes R (T.dual a))

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
