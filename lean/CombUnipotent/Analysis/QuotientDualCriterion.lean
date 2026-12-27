import CombUnipotent.Analysis.QuotientDualDescent
import CombUnipotent.Analysis.QuotientDualTarget
import CombUnipotent.Analysis.QuotientDualCoordinates

/-! # Recognition on actual radical quotients under the Schwartz generation criterion -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open MeasureTheory

variable {H K V U W : Type*} [Group H] [Group K]
  [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] {dg : Measure H} [SigmaFinite dg]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]
  {ρ : H →* (W →L[ℂ] W)} {i : K →* H} {r : H → ℝ}

/-- Independent of any model for the oscillator, the quotient or the ambient group. -/
structure GeneratedCriterion (dg : Measure H) (dk : Measure K) (r : H → ℝ) (i : K →* H)
    (π : H →* (V →L[ℂ] V)) (σ : H →* (U →L[ℂ] U))
    (ρ : H →* (W →L[ℂ] W)) (C : Pairing V W) : Prop where
  compact : Continuous i
  finite : Admissible dk i π
  candidate : SchwartzGenerated dg r i σ
  standard : SchwartzGenerated dg r i ρ
  pairing : Paired π ρ C

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]
  {D : Pairing E F} {L : H → E →L[ℂ] E}
  {a : H →* ((E ⧸ D.ker) →L[ℂ] (E ⧸ D.ker))}
  {s : H →* ((F ⧸ D.flip.ker) →L[ℂ] (F ⧸ D.flip.ker))}
  {J : Pairing (E ⧸ D.ker) W} {n : ℕ} {α : Type*} {t : H → Coord n}
  {c η : ℝ} {Ξ : Coord n → ℝ}

namespace GeneratedCriterion
variable (X : GeneratedCriterion dg dk r i a s ρ J) (b : Paired a s (Pairing.reduce D))

include X b in
theorem identify :
    ∃ e : (F ⧸ D.flip.ker) ≃L[ℂ] W,
      (∀ x y, J x (e y) = Pairing.reduce D x y) ∧ ∀ g y, e (s g y) = ρ g (e y) := by
  let : UniformSpace (E ⧸ D.ker) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (E ⧸ D.ker) := isUniformAddGroup_of_addCommGroup
  let : UniformSpace (F ⧸ D.flip.ker) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (F ⧸ D.flip.ker) := isUniformAddGroup_of_addCommGroup
  have := first_quotient D.flip.ker
  have := polynormable_quotient D.flip.ker
  have : CompleteSpace (F ⧸ D.flip.ker) :=
    QuotientAddGroup.completeSpace_right _ D.flip.ker.toAddSubgroup
  exact identify_admissible b X.pairing X.compact X.finite X.candidate X.standard

include X b in
theorem compare (d : RadialPolynomial.Geometry t α) :
    Bounded d c η Ξ a J ↔ Bounded d c η Ξ a (Pairing.reduce D) := by
  obtain ⟨e,he,_⟩ := X.identify b
  constructor
  · rintro ⟨f,p,q,hf,hw,hp,hq,he'⟩
    refine ⟨f,p,q.comp e.toLinearEquiv.toLinearMap,hf,hw,hp,hq.comp e.continuous,fun g x y ↦ ?_⟩
    rw [← he]
    exact he' g x (e y)
  · rintro ⟨f,p,q,hf,hw,hp,hq,he'⟩
    refine ⟨f,p,q.comp e.symm.toLinearEquiv.toLinearMap,hf,hw,hp,
      hq.comp e.symm.continuous,fun g x y ↦ ?_⟩
    have eq := he' g x (e.symm y)
    rw [← he,e.apply_symm_apply] at eq
    exact eq

include X b in
theorem bounded_iff (hl : ∀ g x, a g (D.ker.mkQ x) = D.ker.mkQ (L g x))
    (d : RadialPolynomial.Geometry t α) (hΞ : ∀ u, 0 < Ξ u) :
    Bounded d c η Ξ a J ↔ Nonempty (ReducedBound D L t c η Ξ) := by
  obtain ⟨e,he,_⟩ := X.identify b
  exact QuotientDual.bounded_iff d hΞ hl e he

include X b in
theorem greatest_iff (d : RadialPolynomial.Geometry t α) :
    IsGreatest {z : ℝ | Bounded d c z Ξ a J} η ↔
      IsGreatest {z : ℝ | Bounded d c z Ξ a (Pairing.reduce D)} η := by
  simp_rw [X.compare b d]

end GeneratedCriterion

section
variable {G E F U V : Type*} [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V} {C : ℝ}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  (T : Positive.Target H B) (I : MatrixIntegral dg A B p q C)


  {dh : Measure H} [SigmaFinite dh] [FirstCountableTopology (CompletedTensor U V)]
  {J : Pairing (CompletedTensor E F ⧸ I.form.ker) W}

attribute [local instance] CompletedTensor.polynormable

theorem Sharp.generated {d : RadialPolynomial.Geometry t α} (hs : Sharp T I d c η Ξ)
    (X : GeneratedCriterion dh dk r i (T.onQuotient I) (T.onRight I) ρ J) :
    IsGreatest {z : ℝ | Bounded d c z Ξ (T.onQuotient I) J} η :=
  (X.greatest_iff (paired T I) d).mpr hs.1

end
end BMSZ.Analysis.QuotientDual
