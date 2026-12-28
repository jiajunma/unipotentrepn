import CombUnipotent.Theory.GoodIntegralScale

/-! # Normalizing a given equivariant isomorphism -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

open IntegralChange

variable {S A : Stage} {n : ℕ} {X Y : Smooth S}

theorem rescale_apply {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [ContinuousConstSMul ℂ F]
    (c : ℂ) (hc : c ≠ 0) (i : E ≃L[ℂ] F) (x : E) :
    rescale c hc i x = c • i x := rfl

theorem isometry (i : X.E ≃L[ℂ] Y.E) (h : ∀ g x, i (X.π g x) = Y.π g (i x))
    (v : Witness X) (w : Witness Y) (hu : UniqueMetric X) (hn : Nontrivial X.E) :
    ∃ c : ℂ, ∃ hc : c ≠ 0,
      (∀ g x, rescale c hc i (X.π g x) = Y.π g (rescale c hc i x)) ∧
      ∀ x y, metric w (rescale c hc i x) (rescale c hc i y) = metric v x y := by
  obtain ⟨r,hr,he⟩ := proportional v (pull w i h) hu hn
  obtain ⟨c,hc,hc'⟩ := scalar_normalization r hr
  refine ⟨c,hc,fun g x ↦ ?_,fun x y ↦ ?_⟩
  · rw [rescale_apply,rescale_apply,map_smul,h]
  · change ∀ a b, metric w (i a) (i b) = (r : ℂ) * metric v a b at he
    rw [rescale_apply,rescale_apply,map_smulₛₗ (metric w),LinearMap.smul_apply,
      map_smul,smul_eq_mul,smul_eq_mul,he,← mul_assoc,← mul_assoc,hc',one_mul]

end BMSZ.Theory.GoodIntegral
