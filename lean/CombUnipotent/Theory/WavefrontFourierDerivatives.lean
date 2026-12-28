import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Rapid decay in each coordinate of an exterior product -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem decay_along (L : E →L[ℝ] F) (f : 𝓢(F,ℂ)) (k n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖L x‖^k * ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ A := by
  obtain ⟨C,hC,h⟩ := f.decay k n
  refine ⟨C * ‖L‖ ^ n,by positivity,fun x ↦ ?_⟩
  have hb := (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) x (by simp)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (h (L x)) (by positivity))

def firstFactor (f : 𝓢(E,ℂ)) : E × F → ℂ := f ∘ ContinuousLinearMap.fst ℝ E F

def secondFactor (g : 𝓢(F,ℂ)) : E × F → ℂ := g ∘ ContinuousLinearMap.snd ℝ E F

theorem product_decay (f : 𝓢(E,ℂ)) (g : 𝓢(F,ℂ)) (k n m : ℕ) :
    ∃ A : ℝ, ∀ x : E × F,
      ‖x‖^k * (‖iteratedFDeriv ℝ n (firstFactor f) x‖ * ‖iteratedFDeriv ℝ m (secondFactor g) x‖) ≤ A := by
  obtain ⟨R,hR,hr⟩ := decay_along (ContinuousLinearMap.fst ℝ E F) f k n
  obtain ⟨S,_,hs⟩ := decay_along (ContinuousLinearMap.snd ℝ E F) g k m
  obtain ⟨A,hA,ha⟩ := decay_along (ContinuousLinearMap.fst ℝ E F) f 0 n
  obtain ⟨B,_,hb⟩ := decay_along (ContinuousLinearMap.snd ℝ E F) g 0 m
  simp only [pow_zero,one_mul] at ha hb
  refine ⟨max (R * B) (A * S),fun x ↦ ?_⟩
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h|h
  · rw [max_eq_right h,mul_left_comm]
    exact le_max_of_le_right (mul_le_mul (ha x) (hs x) (by positivity) hA)
  rw [max_eq_left h,← mul_assoc]
  exact le_max_of_le_left (mul_le_mul (hr x) (hb x) (norm_nonneg _) (by positivity))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
