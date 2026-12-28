import CombUnipotent.Theory.WavefrontFourierDerivatives

/-! # An exterior product of complex Schwartz functions -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

def exterior (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) : 𝓢(E × F,ℂ) where
  toFun x := f x.1 * g x.2
  smooth' := ((f.smooth ⊤).comp contDiff_fst).mul ((g.smooth ⊤).comp contDiff_snd)
  decay' k n := by
    choose A hA using fun i ↦ product_decay f g k i (n-i)
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A i,fun x ↦ ?_⟩
    have hf : ContDiff ℝ ∞ (firstFactor (F := F) f) := (f.smooth ⊤).comp contDiff_fst
    have hg : ContDiff ℝ ∞ (secondFactor (E := E) g) := (g.smooth ⊤).comp contDiff_snd
    have h := norm_iteratedFDeriv_mul_le hf hg x (n := n) (by simp)
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg (norm_nonneg _) _)).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc (n.choose i : ℝ),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hA i x) (Nat.cast_nonneg _)

theorem exterior_apply (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) (x : E × F) :
    exterior f g x = f x.1 * g x.2 := rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
