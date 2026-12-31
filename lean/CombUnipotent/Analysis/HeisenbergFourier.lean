import CombUnipotent.Analysis.HeisenbergComposition
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The symplectic Fourier operator for the central character exp(i z) -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Fourier
open FourierTransform

abbrev E (l : ℕ) := EuclideanSpace ℝ (Fin l)

def forget (l : ℕ) : E l ≃L[ℝ] Coord l :=
  (WithLp.linearEquiv 2 ℝ (Fin l → ℝ)).toContinuousLinearEquiv

theorem volume_forget (l : ℕ) : MeasurePreserving (forget l) :=
  PiLp.volume_preserving_ofLp _

theorem change_measure (f : Coord l → ℂ) :
    ∫ y : E l, f (forget l y) = ∫ y, f y :=
  (volume_forget l).integral_comp (forget l).toHomeomorph.toMeasurableEquiv.measurableEmbedding f

def lift (l : ℕ) : Model l ≃L[ℂ] 𝓢(E l,ℂ) :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (forget l))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (forget l).symm)
    (by ext u x; change u ((forget l).symm (forget l x)) = u x; rw [ContinuousLinearEquiv.symm_apply_apply])
    (by ext u x; change u (forget l ((forget l).symm x)) = u x; rw [ContinuousLinearEquiv.apply_symm_apply])

def raw (l : ℕ) : Model l ≃L[ℂ] Model l :=
  ((lift l).trans (fourierCLE ℂ 𝓢(E l,ℂ))).trans (lift l).symm

theorem raw_apply (u : Model l) (x : Coord l) :
    raw l u x = ∫ y, chi (-2 * π * dot y x) * u y := by
  change 𝓕 (lift l u) ((forget l).symm x) = _
  rw [← SchwartzMap.fourier_coe, Real.fourier_eq',
    ← change_measure (fun y ↦ chi (-2 * π * dot y x) * u y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hd : ⟪y,(forget l).symm x⟫_ℝ = dot (forget l y) x := by
    rw [PiLp.inner_apply]
    change (∑ i, ⟪(forget l y) i,x i⟫_ℝ) = _
    simp [dot,mul_comm]
  dsimp only
  rw [hd]
  rfl

theorem raw_pair (u v : Model l) : pairing (raw l u) (raw l v) = pairing u v := by
  unfold pairing
  rw [← change_measure, ← change_measure (fun x ↦ u x * star (v x))]
  have ht (f : Model l) (x : E l) : raw l f (forget l x) = 𝓕 (lift l f) x := by
    change 𝓕 (lift l f) ((forget l).symm (forget l x)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  simp only [ht]
  exact SchwartzMap.integral_inner_fourier_fourier (lift l v) (lift l u)

def freq (l : ℕ) : Coord l := fun _ ↦ log (2 * π)

def transform (l : ℕ) : Model l ≃L[ℂ] Model l := (raw l).trans (intertwiner (freq l))

theorem iso (u v : Model l) : pairing (transform l u) (transform l v) = pairing u v :=
  (scale_unitary _ _ _).trans (raw_pair u v)

theorem transform_apply (u : Model l) (x : Coord l) :
    transform l u x = factor (freq l) * ∫ y, chi (-dot y x) * u y := by
  change scale (freq l) (raw l u) x = _
  rw [scale_apply, raw_apply]
  refine congrArg (factor (freq l) * ·) ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hd : dilate (freq l) x = (2*π)⁻¹ • x := by
    ext i
    simp [dilate,freq,exp_neg,exp_log (by positivity : 0 < 2*π)]
  dsimp only
  rw [hd,dot_smul, show -2 * π * ((2 * π)⁻¹ * dot y x) = -dot y x by
    field_simp [Real.pi_pos.ne']]

end Fourier

end BMSZ.Analysis.Heisenberg
