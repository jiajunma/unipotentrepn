import CombUnipotent.Analysis.NativeSecondBlock
import CombUnipotent.Analysis.NativeStarAction
import CombUnipotent.Analysis.NativeSmooth

/-! # Smoothness and moderate growth of the quotient (7.5) -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic RadialGrowth QuotientDual OpenCell
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  polynormable_quotient first_quotient

variable {A U R : ClassicalGroup} {E V F W : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]

omit [IsTopologicalAddGroup W] in
theorem SmoothModerate.on_tensor {α : A.G → Pairing F W} (T : Positive.Target U.G α)
    (h : SmoothModerate U T.act) (E : Type) [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
    [FirstCountableTopology E] : SmoothModerate U (T.onTensor E) := by
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace F := h.complete
  have := h.poly
  have := h.count
  have := h.separated
  refine ⟨inferInstance, inferInstance, inferInstance, ?_,
    Closure.right_continuous h.strong, ?_, h.growth.right_tensor (fun _ ↦ Real.exp_pos _) E⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  intro p hp
  have hs : Closure.Smooth (T.act ∘ p) := h.smooth p hp
  exact hs.tensor

namespace Block.System
variable (B : Block.System A U R)
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  {ρ : R.G →* (F →L[ℂ] F)} {τ : R.G →* (W →L[ℂ] W)} {C : Pairing F W}

theorem restrict_second (h : SmoothModerate R ρ) : SmoothModerate U (ρ.comp B.ι) := by
  refine ⟨h.poly,h.separated,h.count,h.complete,fun y ↦ (h.strong y).comp B.cont_ι,?_,?_⟩
  · intro p hp
    apply h.smooth (B.ι ∘ p)
    exact ⟨B.cont_ι.comp hp.cont, by rw [Function.comp_apply,hp.zero,map_one],
      fun s t ↦ by simp only [Function.comp_apply,hp.add,map_mul]⟩
  intro p hp
  obtain ⟨n,q,hq,hb⟩ := h.growth p hp
  refine ⟨n,q,hq,fun y x ↦ ?_⟩
  rw [← B.weight_second y]
  exact hb _ _

/-- JAMS, p. 39. The representation on the left radical quotient of
(7.4) is smooth Fréchet of moderate growth, with no length hypothesis. -/
theorem star_smooth (a : SmoothModerate A π) (h : SmoothModerate R ρ)
    (b : QuotientDual.Paired ρ τ C) {dg : Measure A.G} {r s c}
    (I : MatrixIntegral dg (coefficients π J) (fun g ↦ coefficients ρ C (B.j g)) r s c) :
    SmoothModerate U ((b.starTarget B.j B.ι B.commute).onQuotient I) := by
  have := a.poly
  have := a.count
  have := h.poly
  have := h.count
  have := Pairing.closed_kernel (A := I.form) I.continuous_form
  let T := b.starTarget B.j B.ι B.commute
  have hs := SmoothModerate.on_tensor (A := A) T (B.restrict_second h) E
  exact hs.descend I.form.ker.mkQL I.form.ker.isOpenMap_mkQ I.form.ker.mkQ_surjective
    (fun _ _ ↦ rfl) (QuotientAddGroup.completeSpace_right _ I.form.ker.toAddSubgroup)

/-- Definition 7.2 supplies the integral as well as the smooth action
on the quotient with this Haar normalization. -/
theorem star_lift [IsTopologicalAddGroup V] (a : SmoothModerate A π) (h : SmoothModerate R ρ)
    (b : QuotientDual.Paired ρ τ C) (dg : Measure A.G) [dg.IsHaarMeasure]
    (hc : ConvergentPair A.native.geometry R.native.geometry A.sig.kind.mult U.sig.dim
      A.native.profile R.native.profile π J ρ C) :
    ∃ r s c, ∃ I : MatrixIntegral dg (coefficients π J) (fun g ↦ coefficients ρ C (B.j g)) r s c,
      0 ≤ c ∧ SmoothModerate U ((b.starTarget B.j B.ι B.commute).onQuotient I) := by
  obtain ⟨r,s,c,hc,⟨I⟩⟩ := B.star dg a.strong h.strong hc
  exact ⟨r,s,c,I,hc,B.star_smooth a h b I⟩

end Block.System
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
