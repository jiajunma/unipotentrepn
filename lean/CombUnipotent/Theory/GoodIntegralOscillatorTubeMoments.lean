import CombUnipotent.Theory.GoodIntegralOscillatorTubeConvolution

/-! # Continuous multiplication on the nullspace of polynomial moments -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis MeasureTheory Module Topology Filter
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Tube
namespace FiniteFunction

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] (A : Subalgebra ℂ (K → ℂ))

def nullspace : Submodule ℂ C(K,ℂ) :=
  ⨅ p : {p : C(K,ℂ) // ⇑p ∈ A}, (Cutoff.form μ p.val).ker

theorem mem_nullspace {f : C(K,ℂ)} :
    f ∈ nullspace μ A ↔ ∀ p : C(K,ℂ), ⇑p ∈ A → (∫ x, p x * f x ∂μ) = 0 := by
  rw [nullspace,Submodule.mem_iInf]
  exact ⟨fun h p hp ↦ h ⟨p,hp⟩,fun h p ↦ h p p.prop⟩

theorem closed_nullspace : IsClosed (nullspace μ A : Set C(K,ℂ)) := by
  rw [nullspace,Submodule.coe_iInf]
  exact isClosed_iInter fun p ↦ isClosed_eq (SiegelFourier.bounded μ p.val) continuous_const

theorem polynomial_mul (p : C(K,ℂ)) (hp : ⇑p ∈ A) (f : C(K,ℂ))
    (hf : f ∈ nullspace μ A) : p * f ∈ nullspace μ A := by
  apply (mem_nullspace ..).mpr
  intro q hq
  have he := (mem_nullspace ..).mp hf (q*p) (A.mul_mem hq hp)
  simpa only [mul_apply,mul_assoc] using he

variable (z : C(K,ℂ)) (hz : ⇑z ∈ A) (hs : (fun x ↦ conj (z x)) ∈ A)

def image : C(K,Set.range z) := ⟨_,z.continuous.rangeFactorization⟩

include hz hs in
theorem continuous_mul (g : C(Set.range z,ℂ)) :
    ∀ f ∈ nullspace μ A, g.comp (image z) * f ∈ nullspace μ A := by
  let : CompactSpace (Set.range z) := isCompact_iff_compactSpace.mp (isCompact_range z.continuous)
  induction g using ContinuousMap.induction_on_of_compact with
  | const c =>
    intro f hf
    exact (nullspace μ A).smul_mem c hf
  | id => exact polynomial_mul μ A z hz
  | star_id => exact polynomial_mul μ A (Star.star z) hs
  | add g h ig ih =>
    intro f hf
    rw [show (g+h).comp (image z) =
      g.comp (image z) + h.comp (image z) by rfl,add_mul]
    exact Submodule.add_mem _ (ig f hf) (ih f hf)
  | mul g h ig ih =>
    intro f hf
    rw [show (g*h).comp (image z) =
      g.comp (image z) * h.comp (image z) by rfl,mul_assoc]
    exact ig _ (ih f hf)
  | frequently g hg =>
    intro f hf
    have hc : Continuous (fun u : C(Set.range z,ℂ) ↦ u.comp (image z)) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_fst.eval ((image z).continuous.comp continuous_snd))
    exact (closed_nullspace μ A).mem_of_frequently_of_tendsto
      (hg.mono (fun _ h ↦ h f hf)) ((hc.mul (continuous_const (y := f))).tendsto g)

end FiniteFunction
end OscillatorChoice.Rallis.Tube

end BMSZ.Theory.GoodIntegral
