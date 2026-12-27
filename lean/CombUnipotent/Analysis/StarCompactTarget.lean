import CombUnipotent.Analysis.StarCompactPaired
import CombUnipotent.Analysis.QuotientDualModerate

/-! # Passage from the open orbit to the functor in Theorem 7.12 -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {G E F X Y : Type*}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {A : G → Pairing E F}
  {a : G → U →L[ℂ] U} {b : G → W →L[ℂ] W}
  {p : CompletedTensor E U →L[ℂ] X} {q : CompletedTensor E W →L[ℂ] Y}
variable {D : Type*}
  {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y}

variable {P : Seminorm ℂ (CompletedTensor E U)}
  {Q : Seminorm ℂ (CompletedTensor F V)} {c : ℝ} {B' : G → Pairing U V}

namespace IntegralTests
open CompletedTensor

theorem Presents.of_target [IsTopologicalAddGroup F] [IsTopologicalAddGroup V]
    (I : MatrixIntegral dg A B' P Q c)
    (he : ∀ g u v, B' g u v = B (a g u) v) (φ : X ≃L[ℂ] Star I.form)
    (hφ : ∀ k z, φ (t k (φ.symm (I.form.ker.mkQ z))) =
      I.form.ker.mkQ (map (ContinuousLinearMap.id ℂ E) (s k) z)) :
    Presents dg A B a s t := by
  refine ⟨_,⟨(matrix I he).transport φ.symm⟩,fun k x ↦ ?_⟩
  apply φ.injective
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact (hφ k x).symm

end IntegralTests
end BMSZ.Analysis.StarExact
