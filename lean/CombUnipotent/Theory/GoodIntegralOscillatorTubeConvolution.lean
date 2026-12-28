import CombUnipotent.Theory.GoodIntegralOscillatorTubeExpansion

/-! # Convolution of finite functions tested by algebraic duals -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MeasureTheory Module
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Tube
namespace FiniteFunction
open FineSections

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  {f : K → ℂ}
open Analysis.SectionTen.Moment.Fock
variable {p : K → ℂ}

theorem left (hf : FiniteFunction f) : FiniteMap (fun k x ↦ f (k⁻¹*x)) := by
  obtain ⟨b⟩ := hf.expansion
  refine ⟨Fin b.n,inferInstance,b.r,fun i k ↦ b.l i k⁻¹,
    fun i ↦ (b.left i).comp continuous_inv,fun k ↦ ?_⟩
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b.product]

theorem right (hf : FiniteFunction f) : FiniteMap (fun k x ↦ f (x*k)) := by
  obtain ⟨b⟩ := hf.expansion
  refine ⟨Fin b.n,inferInstance,b.l,b.r,b.right,fun k ↦ ?_⟩
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,b.product]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] in
theorem weighted {g : K → K → ℂ} (hg : FiniteMap g) (hp : Continuous p) :
    FiniteMap (fun k ↦ p k • g k) := by
  obtain ⟨ι,_,v,a,ha,he⟩ := hg
  refine ⟨ι,inferInstance,v,fun i k ↦ p k * a i k,fun i ↦ hp.mul (ha i),fun k ↦ ?_⟩
  simp only [he,Finset.smul_sum,smul_smul]

variable [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableMul K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

theorem convolution (hf : FiniteFunction f) (hp : FiniteFunction p) (l : Dual ℂ (K → ℂ)) :
    (∫ t, p t * l (fun x ↦ f (t⁻¹*x)) ∂μ) =
      ∫ t, f t⁻¹ * l (fun x ↦ p (x*t)) ∂μ := by
  obtain ⟨u,hu⟩ := FiniteMap.exists_integral μ (weighted hf.left hp.cont)
  obtain ⟨v,hv⟩ := FiniteMap.exists_integral μ (weighted hp.right (hf.cont.comp continuous_inv))
  have he : u = v := by
    funext x
    let pr : Dual ℂ (K → ℂ) := LinearMap.proj x
    change pr u = pr v
    rw [hu,hv]
    change (∫ t, p t * f (t⁻¹*x) ∂μ) = ∫ t, f t⁻¹ * p (x*t) ∂μ
    rw [← integral_mul_left_eq_self (μ := μ) (fun t ↦ p t * f (t⁻¹*x)) x]
    simp only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,mul_comm]
  simpa only [hu,hv,map_smul,smul_eq_mul,Function.comp_apply] using congrArg l he

end FiniteFunction
end OscillatorChoice.Rallis.Tube

end BMSZ.Theory.GoodIntegral
