import CombUnipotent.Theory.WavefrontFourierMean

/-! # Iterated derivatives of a varying affine restriction -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def affinePull (φ : 𝓢(H,ℂ)) (A : P → E →L[ℝ] H) (b : P → H) (p : P) (x : E) : ℂ :=
  φ (A p x + b p)

variable (φ : 𝓢(H,ℂ)) (A : P → E →L[ℝ] H) (b : P → H)

theorem affine_jet (n : ℕ) (x : E) (p : P) :
    jet (affinePull φ A b) n x p =
      (iteratedFDeriv ℝ n φ (A p x + b p)).compContinuousLinearMap (fun _ ↦ A p) := by
  have hf : ContDiff ℝ ∞ (fun z ↦ φ (z + b p)) :=
    (φ.smooth ⊤).comp (contDiff_id.add contDiff_const)
  change iteratedFDeriv ℝ n ((fun z ↦ φ (z + b p)) ∘ A p) x = _
  rw [(A p).iteratedFDeriv_comp_right hf x (by simp),iteratedFDeriv_comp_add_right]

theorem affine_continuous [TopologicalSpace P]
    (hA : Continuous A) (hb : Continuous b) (n : ℕ) (x : E) :
    Continuous (jet (affinePull φ A b) n x) := by
  have e : jet (affinePull φ A b) n x =
      fun p ↦ (iteratedFDeriv ℝ n φ (A p x + b p)).compContinuousLinearMap
        (fun _ ↦ A p) := funext (affine_jet φ A b n x)
  rw [e]
  let T := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n ↦ E) (fun _ ↦ H) ℂ
  have hc : Continuous (fun p ↦ T (fun _ ↦ A p)) :=
    (map_continuous T).comp (continuous_pi fun _ ↦ hA)
  exact hc.clm_apply (((φ.smooth ⊤).continuous_iteratedFDeriv (by simp)).comp
    ((hA.clm_apply continuous_const).add hb))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
