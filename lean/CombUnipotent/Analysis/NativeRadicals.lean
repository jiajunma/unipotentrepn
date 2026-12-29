import CombUnipotent.Analysis.NativeSmooth
import CombUnipotent.Analysis.NativeRight

/-!
# The two radical quotients in JAMS 6.12

Smoothness, uniform moderate growth and the Fréchet conditions do not use
Howe's length theorem. The categorical conclusion below uses length only
on two ordinary full lifts with the given oscillator.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open MeasureTheory Symplectic Heisenberg QuotientDual
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable polynormable_quotient first_quotient

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) p q c)
  (b : Contragredient P.source π σ J)

include b

theorem radical_smooth :
    SmoothModerate S ((Symplectic.target P.ω).onQuotient I) ∧
      SmoothModerate S ((Symplectic.target P.ω).onRight I) := by
  have := b.left.poly
  have := b.left.count
  have := b.right.poly
  have := b.right.count
  have := b.right.conjugate.poly
  have := b.right.conjugate.count
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  constructor
  · have := Pairing.closed_kernel (A := I.form) I.continuous_form
    obtain ⟨f, hq, ho, _, he⟩ := project_input P.ω I
    exact (P.full_smooth π).descend f ho hq.surjective he
      (QuotientAddGroup.completeSpace_right _ I.form.ker.toAddSubgroup)
  have := Pairing.closed_kernel (A := I.form.flip) (I.continuous_form.comp continuous_swap)
  obtain ⟨f, ho, hq, _, he⟩ := right_projection P.ω I b.pairing
  exact (P.full_smooth (conjugateAction σ)).conjugate.descend f ho hq he
    (QuotientAddGroup.completeSpace_right _ I.form.flip.ker.toAddSubgroup)

theorem dual_of_full
    (h₁ : CasselmanWallach P.target (full P.ω π))
    (h₂ : CasselmanWallach P.target (full P.ω (conjugateAction σ)))
    (hp : Projects P.ω I π)
    (hb : QuotientDual.Paired ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form)) :
    Contragredient P.target ((Symplectic.target P.ω).onQuotient I)
      ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) := by
  obtain ⟨m, n⟩ := P.radical_smooth I b
  refine ⟨?_, ?_, hb⟩
  · have := m.separated
    have := m.count
    obtain ⟨f, hq, ho, _, he⟩ := hp
    exact h₁.descend f ho hq.surjective he m.complete
  have := n.separated
  have := n.count
  obtain ⟨f, ho, hq, _, he⟩ := right_projection P.ω I b.pairing
  exact h₂.conjugate.descend f ho hq he n.complete

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
