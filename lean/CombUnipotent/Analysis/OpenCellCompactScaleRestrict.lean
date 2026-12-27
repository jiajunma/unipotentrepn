import CombUnipotent.Analysis.OpenCellCompactScaleLinear

/-! # Restricted affine change of variables on a single coordinate orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal
namespace ParabolicScale
open MeasureTheory.Measure
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  (dx : Measure E) [dx.IsAddHaarMeasure] (dy : Measure N) [dy.IsAddHaarMeasure]

theorem pair_restrict {P : Type*} (q : P → E × N) (hq : MeasurableSet (Set.range q))
    (A : E →L[ℝ] E) (B : N →L[ℝ] N) (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (w : E → N) (hw : Measurable w)
    (m : P → P) (hm : Function.Surjective m)
    (he : ∀ p, (A (q p).1,w (q p).1+B (q p).2) = q (m p))
    (f : E × N → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z in Set.range q, f (A z.1,w z.1+B z.2) ∂dx.prod dy) =
      ((factor A*factor B : ℝ≥0) : ℝ≥0∞) * ∫⁻ z in Set.range q, f z ∂dx.prod dy := by
  let L (z : E × N) := (A z.1,w z.1+B z.2)
  have hL : Function.Injective L := by
    intro x y h
    have h₁ : A x.1 = A y.1 := congrArg Prod.fst h
    have h₂ : w x.1+B x.2 = w y.1+B y.2 := congrArg Prod.snd h
    have h₃ := (LinearMap.equivOfDetNeZero A.toLinearMap ha).injective h₁
    rw [h₃] at h₂
    exact Prod.ext h₃ ((LinearMap.equivOfDetNeZero B.toLinearMap hb).injective (add_left_cancel h₂))
  have hs (x) : L x ∈ Set.range q ↔ x ∈ Set.range q := by
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨p,rfl⟩ := hm v
      exact ⟨p,hL ((he p).trans hv)⟩
    · rintro ⟨p,rfl⟩
      exact ⟨m p,(he p).symm⟩
  rw [← lintegral_indicator hq,← lintegral_indicator hq]
  refine Eq.trans ?_ (linear_pair dx dy A B ha hb w hw _ (hf.indicator hq))
  apply lintegral_congr
  intro z
  change (Set.range q).indicator (f ∘ L) z = (Set.range q).indicator f (L z)
  simp only [Set.indicator,hs,Function.comp_apply]

end ParabolicScale
end Compact
end BMSZ.Analysis.OpenCell
