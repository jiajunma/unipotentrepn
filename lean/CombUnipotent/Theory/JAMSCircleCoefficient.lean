import CombUnipotent.Theory.JAMSCircleFrequency
import CombUnipotent.Theory.JAMSCircleFrequencyProofs
import CombUnipotent.Theory.JAMSCircleFrequencyIdentities
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! # A continuous dual Fourier coefficient with the same weight as its vector -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open MeasureTheory

variable {T : ℝ} [Fact (0 < T)]

theorem shifted_frequency (n : ℤ) (s : AddCircle T) (f : AddCircle T → ℂ) :
    AddCircle.fourierCoeff (fun t ↦ f (s + t)) n =
      AddCircle.fourier n s * AddCircle.fourierCoeff f n := by
  refine translate_frequency T n s f ?_
  intro t
  rw [character_sum, ← mul_assoc, cancel_frequency, one_mul]

theorem eigen_frequency (n : ℤ) (c : ℂ) :
    AddCircle.fourierCoeff (fun t : AddCircle T ↦ AddCircle.fourier n t * c) n = c := by
  simp only [AddCircle.fourierCoeff, smul_eq_mul, ← mul_assoc]
  have hc : ∀ t : AddCircle T, AddCircle.fourier (-n) t * AddCircle.fourier n t = 1 :=
    fun t ↦ (mul_comm _ _).trans (cancel_frequency T n t)
  simp only [hc, one_mul]
  simp

def frequencyForm (T : ℝ) [Fact (0 < T)] (n : ℤ) : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  let F : C(AddCircle T, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f ↦ AddCircle.fourierCoeff f n
    map_add' := fun f g ↦ frequency_additive T f g n
    map_smul' := fun c f ↦ AddCircle.fourierCoeff_const_mul f c n }
  F.mkContinuous 1 (fun f ↦ by rw [one_mul]; exact frequency_norm_bound T f n)

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  (σ : AddCircle T → V →L[ℂ] V) (L : V →L[ℂ] ℂ)
  (hj : Continuous fun p : V × AddCircle T ↦ σ p.2 p.1)

/-- The map into continuous functions makes continuity of the Fourier
coefficient follow from the sup norm bound. -/
def circleCoefficient (hj : Continuous fun p : V × AddCircle T ↦ σ p.2 p.1) :
    V →L[ℂ] C(AddCircle T, ℂ) where
  toFun v := ⟨fun t ↦ L (σ t v),
    L.continuous.comp (hj.comp (continuous_const.prodMk continuous_id))⟩
  map_add' v w := ContinuousMap.ext fun t ↦ by
    change L (σ t (v + w)) = L (σ t v) + L (σ t w)
    rw [map_add, map_add]
  map_smul' c v := ContinuousMap.ext fun t ↦ by
    change L (σ t (c • v)) = c • L (σ t v)
    rw [map_smul, map_smul]
  cont := ContinuousMap.continuous_of_continuous_uncurry _ (L.continuous.comp hj)

variable (hσ : ∀ s t v, σ (s + t) v = σ s (σ t v))

include hσ in
theorem vector_covariance [SeparatingDual ℂ V] (n : ℤ) (v w : V)
    (hw : ∀ l : V →L[ℂ] ℂ, l w = AddCircle.fourierCoeff (fun t ↦ l (σ t v)) n)
    (s : AddCircle T) : σ s w = AddCircle.fourier n s • w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  change (l.comp (σ s)) w = l (AddCircle.fourier n s • w)
  rw [hw, map_smul, smul_eq_mul, hw, ← shifted_frequency n s]
  simp only [ContinuousLinearMap.comp_apply, hσ]

include hj hσ in
theorem dual_covariance (n : ℤ) (w : V) (hL : L w ≠ 0)
    (hw : ∀ s, σ s w = AddCircle.fourier n s • w) :
    ∃ l : V →L[ℂ] ℂ, l w ≠ 0 ∧
      ∀ s v, l (σ s v) = AddCircle.fourier n s * l v := by
  refine ⟨(frequencyForm T n).comp (circleCoefficient σ L hj), ?_, ?_⟩
  · change AddCircle.fourierCoeff (fun t ↦ L (σ t w)) n ≠ 0
    simp only [hw, map_smul, smul_eq_mul]
    rwa [eigen_frequency]
  · intro s v
    change AddCircle.fourierCoeff (fun t ↦ L (σ t (σ s v))) n =
      AddCircle.fourier n s * AddCircle.fourierCoeff (fun t ↦ L (σ t v)) n
    rw [← shifted_frequency n s]
    simp only [← hσ, add_comm s]

end BMSZ.Theory.Paper.JAMS.RankTwo
