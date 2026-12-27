import CombUnipotent.Analysis.OpenCellClosureCriterion

/-! # Mixed invariance from the coefficients before integration -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open StarExact

variable {G H E U F V F' V' : Type*} [Group H]
  [MeasurableSpace G] {μ : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F']
  [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace V']
  {A : G → Pairing E U} {S : G → Pairing F V}
  {S' : G → Pairing F' V'}
  {r : Seminorm ℂ (CompletedTensor E F)} {s : Seminorm ℂ (CompletedTensor U V)}
  {r' : Seminorm ℂ (CompletedTensor E F')} {s' : Seminorm ℂ (CompletedTensor U V')}
  {C C' : ℝ}
  {ρ : H → F' →L[ℂ] F'} {τ : H → V →L[ℂ] V} {b : V →L[ℂ] V'}

theorem invariant_of_formula (J : MatrixIntegral μ A S' r' s' C')
    (h : ∀ k g f y, S' g (ρ k f) (b y) = S' g f (b (τ k⁻¹ y))) :
    Invariant J.form (CompletedTensor.map (ContinuousLinearMap.id ℂ U) b)
       (right E ∘ ρ) (fun k ↦ CompletedTensor.map (ContinuousLinearMap.id ℂ U) (τ k)) := by
  intro k
  let L := right E (ρ k)
  let R := CompletedTensor.map (ContinuousLinearMap.id ℂ U) b
  let T := CompletedTensor.map (ContinuousLinearMap.id ℂ U) (τ k⁻¹)
  let P := ((J.form.comp L.toLinearMap).flip.comp R.toLinearMap).flip
  let Q := (J.form.flip.comp (R.comp T).toLinearMap).flip
  have hP : Continuous fun z : CompletedTensor E F' × CompletedTensor U V ↦ P z.1 z.2 :=
    J.continuous_form.comp (L.continuous.prodMap R.continuous)
  have hQ : Continuous fun z : CompletedTensor E F' × CompletedTensor U V ↦ Q z.1 z.2 :=
    J.continuous_form.comp (continuous_id.prodMap (R.comp T).continuous)
  have he : P = Q := by
    refine tensor_ext P Q hP hQ (fun x f y v ↦ ?_)
    change J.form (L (pureTensor x f)) (R (pureTensor y v)) =
      J.form (pureTensor x f) (R (T (pureTensor y v)))
    simp only [L,R,T,right,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,J.formula,h]
  exact fun x z ↦ congrArg (fun D ↦ D x z) he

end Closure
end BMSZ.Analysis.OpenCell
