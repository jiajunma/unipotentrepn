import CombUnipotent.Analysis.NativeMatchingDensity
import CombUnipotent.Analysis.NativeFirstLift

/-!
# Compact finite dual vectors and a change of Haar measure

Two contragredients to the same smooth action have the same compact
finite functionals on the source. The comparison on the integrated
forms is made before quotienting the completed tensor.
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

theorem Contragredient.match_finite {d : A.CoverData}
    (b : Contragredient d π σ J) (b' : Contragredient d π τ J')
    {w : W} (hw : FiniteOrbit A.native.K.subtype τ w) :
    ∃ v, ∀ x, J x v = J' x w := by
  have := b'.right.poly
  exact b.pairing.match_seed b'.pairing b.left.admissible
    b.right.toSmoothModerate.compact_forward w
    (finite_reproduced A.dk A.native.K.subtype τ w
      ((b'.right.strong _).comp continuous_subtypeVal) hw)

namespace SchrödingerPair

variable {P : SchrödingerPair S A}
  {dg dg' : Measure A.G} [dg.IsHaarMeasure] [dg'.IsHaarMeasure]
  {p p' : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))}
  {q' : Seminorm ℂ (CompletedTensor W (Model P.dim))} {c c' : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (I' : MatrixIntegral dg' (coefficients π J') (fun g ↦ P.ω.coeff (1,g)) p' q' c')
  (b : Contragredient P.source π σ J) (b' : Contragredient P.source π τ J')

omit [IsTopologicalAddGroup V] [IsTopologicalAddGroup W] in
theorem integral_matching {v : V} {w : W} (h : ∀ x, J x v = J' x w)
    (z : CompletedTensor E (Model P.dim)) (f : Model P.dim) :
    I'.form z (pureTensor w f) =
      (haarScalarFactor dg' dg : ℝ) • I.form z (pureTensor v f) := by
  let L : CompletedTensor E (Model P.dim) →L[ℂ] ℂ :=
    ⟨I.form.flip (pureTensor v f),I.continuous_form.comp (continuous_id.prodMk continuous_const)⟩
  let L' : CompletedTensor E (Model P.dim) →L[ℂ] ℂ :=
    ⟨I'.form.flip (pureTensor w f),I'.continuous_form.comp (continuous_id.prodMk continuous_const)⟩
  suffices he : L' = (haarScalarFactor dg' dg : ℝ) • L from DFunLike.congr_fun he z
  apply CompletedTensor.ext
  intro x u
  change I'.form (pureTensor x u) (pureTensor w f) =
    (haarScalarFactor dg' dg : ℝ) • I.form (pureTensor x u) (pureTensor v f)
  rw [I'.formula,I.formula]
  change (∫ g, J' (π g x) w * P.ω.coeff (1,g) u f ∂dg') =
    (haarScalarFactor dg' dg : ℝ) • ∫ g, J (π g x) v * P.ω.coeff (1,g) u f ∂dg
  simp only [h]
  have := A.native.localG
  conv_lhs => rw [isMulLeftInvariant_eq_smul dg' dg,integral_smul_nnreal_measure,NNReal.smul_def]

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
