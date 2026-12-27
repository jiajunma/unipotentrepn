import CombUnipotent.Analysis.OpenCellCompactQuadraticScalar

/-! # Normalized characters on connected families of invertible blocks -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)

theorem scalar_near (h : D.Central) : ∀ᶠ x in 𝓝 D.eye, S.scalar ψ x := by
  have hr (x : D.levi) (hu : IsUnit x.val) : S.related ψ x x := by
    obtain ⟨p,rfl⟩ := S.A_onto x hu
    exact ⟨p,p,1,one_pos,rfl,(one_smul ℝ _).symm,rfl⟩
  have hs (t : ℝ) (ht : 0 < t) : S.related ψ (t • D.eye) D.eye :=
    ⟨1,1,t,ht,rfl,by rw [S.A_one],S.A_one.symm⟩
  filter_upwards [D.local_pair h _ hr (S.related_mul ψ) hs (S.related_conj ψ)] with x hx
  obtain ⟨p,q,c,hc,hpq,rfl,hq⟩ := hx
  refine ⟨p*q⁻¹,c,hc,?_,?_⟩
  · rw [map_mul,hpq,← map_mul,mul_inv_cancel,map_one]
  · have he : S.A q⁻¹ = D.eye := by
      have := S.A_mul q q⁻¹
      rwa [← hq,D.eye_left,mul_inv_cancel,S.A_one,eq_comm] at this
    rw [S.A_mul,he,D.left_eye]

theorem scalar_mul {x y : D.levi} (hx : S.scalar ψ x) (hy : S.scalar ψ y) :
    S.scalar ψ (D.left x y) := by
  obtain ⟨p,c,hc,hp,rfl⟩ := hx
  obtain ⟨q,d,hd,hq,rfl⟩ := hy
  refine ⟨p*q,c*d,mul_pos hc hd,by rw [map_mul,hp,hq,one_mul],?_⟩
  apply Subtype.ext
  change (c • S.top p)*(d • S.top q) = (c*d) • S.top (p*q)
  rw [S.top_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem scalar_right {x y : D.levi} (hy : S.scalar ψ y) :
    S.scalar ψ (D.left x y) ↔ S.scalar ψ x := by
  refine ⟨fun hx ↦ ?_,fun hx ↦ S.scalar_mul ψ hx hy⟩
  obtain ⟨q,d,hd,hq,rfl⟩ := hy
  have hin : S.scalar ψ (d⁻¹ • S.A q⁻¹) := by
    refine ⟨q⁻¹,d⁻¹,inv_pos.mpr hd,?_,rfl⟩
    have := map_mul ψ q q⁻¹
    rwa [hq,one_mul,mul_inv_cancel,map_one,eq_comm] at this
  have he : D.left (D.left x (d • S.A q)) (d⁻¹ • S.A q⁻¹) = x := by
    apply Subtype.ext
    change x.val*(d • S.top q)*(d⁻¹ • S.top q⁻¹) = x.val
    rw [mul_assoc,smul_mul_assoc,mul_smul_comm d⁻¹,smul_smul,mul_inv_cancel₀ hd.ne',
      one_smul,← S.top_mul,mul_inv_cancel,S.top_one,mul_one]
  exact he ▸ S.scalar_mul ψ hx hin

theorem scalar_connected (h : D.Central) {C : Type*} [TopologicalSpace C] [PreconnectedSpace C]
    (f : C → D.levi) (hf : Continuous f) (hu : ∀ z, IsUnit (f z).val)
    (x : C) (hx : f x = D.eye) (y : C) : S.scalar ψ (f y) := by
  have hl : IsLocallyConstant (S.scalar ψ ∘ f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨p,hp⟩ := S.A_onto _ (hu z)
    have ht : Tendsto (fun w ↦ D.left (S.A p⁻¹) (f w)) (𝓝 z) (𝓝 D.eye) := by
      have := ((D.left (S.A p⁻¹)).continuous.comp hf).tendsto z
      rwa [Function.comp_apply,← hp,← S.A_mul,inv_mul_cancel,S.A_one] at this
    filter_upwards [ht.eventually (S.scalar_near ψ h)] with w hw
    have he : D.left (f z) (D.left (S.A p⁻¹) (f w)) = f w := by
      rw [← hp]
      apply Subtype.ext
      change S.top p*(S.top p⁻¹*(f w).val) = (f w).val
      rw [← mul_assoc,← S.top_mul,mul_inv_cancel,S.top_one,one_mul]
    simpa only [Function.comp_apply,he] using propext (S.scalar_right ψ (x := f z) hw)
  change (S.scalar ψ ∘ f) y
  rw [hl.apply_eq_of_preconnectedSpace y x,Function.comp_apply,hx]
  exact (S.scalar_near ψ h).self_of_nhds
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
