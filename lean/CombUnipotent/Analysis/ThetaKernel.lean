import CombUnipotent.Analysis.ThetaMatching

/-!
# Independence of the left radical in the original tensor space

The source action is fixed. No comparison map between the two
smooth dual spaces is required, even on an irreducible object.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory Measure QuotientDual Symplectic Heisenberg
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup}
  {E V W : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {τ : A.G →* (W →L[ℂ] W)}
  {J : Pairing E V} {J' : Pairing E W}

namespace SchrödingerPair

variable {P : SchrödingerPair S A}
  {dg dg' : Measure A.G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
  {p p' : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor W (Model P.dim))} {c c' : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (I' : MatrixIntegral dg' (coefficients π J') (fun g ↦ P.ω.coeff (1,g)) p' q' c')
  (b : Contragredient P.source π σ J) (b' : Contragredient P.source π τ J')

include b b'

theorem integral_kernel_le : I.form.ker ≤ I'.form.ker := by
  intro z hz
  have he : I.form z = 0 := hz
  let L : CompletedTensor W (Model P.dim) →L[ℂ] ℂ :=
    ⟨I'.form z,I'.continuous_form.comp (continuous_const.prodMk continuous_id)⟩
  suffices h : L = 0 from congrArg ContinuousLinearMap.toLinearMap h
  apply CompletedTensor.ext
  intro w f
  have hc : IsClosed {w : W | L (pureTensor w f) = 0} :=
    isClosed_eq (L.continuous.comp (continuous_pureTensor.comp
      (continuous_id.prodMk continuous_const))) continuous_const
  refine closure_minimal ?_ hc (b'.right.toSmoothModerate.compact_dense w)
  intro u hu
  obtain ⟨v,hv⟩ := b.match_finite b' hu
  change I'.form z (pureTensor u f) = 0
  rw [integral_matching I I' hv,he,LinearMap.zero_apply,smul_zero]

/-- Allow different Haar measures, dual actions, pairings, seminorms
and constants for the two integrals on the same oscillator. -/
theorem integral_kernel_eq : I.form.ker = I'.form.ker :=
  le_antisymm (integral_kernel_le I I' b b') (integral_kernel_le I' I b' b)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
