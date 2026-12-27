import CombUnipotent.Analysis.OpenCellCompactPresentTarget

/-! # The full principal-series pairing in its compact model -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped ComplexConjugate
variable {K H U V : Type*} [Group H] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  {π : H → U →L[ℂ] U} {σ : H → V →L[ℂ] V} {B : Pairing U V}
  {l : U →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}

/-- One compact realization of the dual contains conjugates of the other
in its uniform closure. -/
def Opposite (l : U →L[ℂ] C(K,ℂ)) (r : V →L[ℂ] C(K,ℂ)) : Prop :=
  ∀ x, star (l x) ∈ closure (Set.range r)

omit [MeasurableSpace K] [OpensMeasurableSpace K] [IsTopologicalAddGroup U]
  [IsTopologicalAddGroup V] in
theorem scalar_pair (l : U →L[ℂ] C(K,ℂ)) (r : V →L[ℂ] C(K,ℂ)) :
    Induction.CompactPair (fun k ↦ (ContinuousMap.evalCLM ℂ k).comp l)
      (fun k ↦ (ContinuousMap.evalCLM ℂ k).comp r) (LinearMap.mul ℂ ℂ) :=
  ⟨(l.continuous.comp continuous_fst).eval continuous_snd,
    (r.continuous.comp continuous_fst).eval continuous_snd,continuous_fst.mul continuous_snd⟩

omit [IsTopologicalAddGroup V] in
theorem Opposite.detect (h : Opposite l r) (hl : Function.Injective l) (x : U)
    (hx : ∀ y, (∫ k, l x k * r y k ∂dk) = 0) : x = 0 := by
  have hc : Continuous fun f : C(K,ℂ) ↦ ∫ k, l x k * f k ∂dk := by
    have hc' := ((scalar_pair l (ContinuousLinearMap.id ℂ C(K,ℂ))).continuous_form dk).comp
      ((continuous_const (y := x)).prodMk (continuous_id (X := C(K,ℂ))))
    exact hc'
  have hh : (∫ k, l x k * (star (l x)) k ∂dk) = 0 := by
    apply closure_minimal _ (isClosed_eq hc continuous_const) (h x)
    rintro _ ⟨y,rfl⟩
    exact hx y
  have he : (∫ k, ‖l x k‖ ^ 2 ∂dk) = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_zero,← hh]
    exact integral_congr_ae (Eventually.of_forall fun k ↦ by
      change _ = l x k * conj (l x k)
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq])
  apply hl
  rw [map_zero]
  apply ContinuousMap.ext
  intro k
  change l x k = 0
  by_contra hne
  have hq : Continuous fun k ↦ ‖l x k‖ ^ 2 := (l x).continuous.norm.pow 2
  exact (integral_pos_of_integrable_nonneg_ne_zero hq
    (hq.integrable_of_hasCompactSupport (.of_compactSpace _) (μ := dk))
    (fun _ ↦ sq_nonneg _) (x := k) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).ne' he

theorem scalar_paired
    (h : ∀ x y, B x y = ∫ k, l x k * r y k ∂dk)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (h₁ : Opposite l r) (h₂ : Opposite r l)
    (ha : ∀ g x y, (∫ k, l (π g x) k * r y k ∂dk) =
      ∫ k, l x k * r (σ g⁻¹ y) k ∂dk) :
    QuotientDual.Paired π σ B := by
  refine ⟨?_,fun x hx ↦ h₁.detect (dk := dk) hl x ?_,
    fun y hy ↦ h₂.detect (dk := dk) hr y ?_,fun g x y ↦ ?_⟩
  · simp_rw [h]
    exact (scalar_pair l r).continuous_form dk
  · exact fun y ↦ (h _ _).symm.trans (hx y)
  · intro x
    simp_rw [mul_comm (r y _)]
    exact (h _ _).symm.trans (hy x)
  · rw [h,h,ha,inv_inv]

end Compact
end BMSZ.Analysis.OpenCell
