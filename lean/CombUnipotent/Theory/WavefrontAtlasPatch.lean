import CombUnipotent.Theory.WavefrontAtlasDensity

/-! # The two local integrals of a conjugate parameterization -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {z : RealClasses C zs} {μ : Measure (Chart V)} (p : OrbitPatch z)

theorem OrbitPatch.measurable_image : MeasurableSet (p.coord '' p.domain) :=
  p.open_domain.measurableSet.image_of_measurable_injOn p.measurable p.injective

theorem OrbitPatch.ad_image (g : C.realGroup) :
    groupConj g ⁻¹' (p.coord '' p.domain) = (groupConj g⁻¹ ∘ p.coord) '' p.domain := by
  ext x
  constructor
  · rintro ⟨y,hy,e⟩
    refine ⟨y,hy,?_⟩
    rw [Function.comp_apply,e,← groupConj_mul,inv_mul_cancel,groupConj_one]
  rintro ⟨y,hy,rfl⟩
  exact ⟨y,hy,by rw [Function.comp_apply,← groupConj_mul,mul_inv_cancel,groupConj_one]⟩

theorem OrbitPatch.restrict_ad (hμ : LiouvilleRule z μ) (g : C.realGroup) :
    (μ.map (groupConj g)).restrict (p.coord '' p.domain) =
      μ.restrict (p.coord '' p.domain) := by
  have hm := groupConj_measurable g
  have hc := (groupConj_measurable g⁻¹).comp p.measurable
  have hi : Set.InjOn (groupConj g⁻¹ ∘ p.coord) p.domain :=
    fun _ ha _ hb he ↦ p.injective ha hb ((adMatrix g⁻¹).injective he)
  have hs : Set.MapsTo (groupConj g⁻¹ ∘ p.coord) p.domain (stratum z) :=
    fun _ h ↦ groupConj_stratum g⁻¹ z ⟨_,p.image h⟩
  rw [Measure.restrict_map hm p.measurable_image,p.ad_image]
  apply Measure.ext_of_lintegral
  intro q hq
  rw [lintegral_map hq hm]
  refine (hμ _ p.open_domain _ hc hi hs p.weight p.measurable_weight
    (fun x hx ↦ (p.density x hx).ad g⁻¹) _ (hq.comp hm)).trans ?_
  rw [hμ _ p.open_domain _ p.measurable p.injective p.image _ p.measurable_weight
    p.density q hq]
  simp only [Function.comp_apply,← groupConj_mul,mul_inv_cancel,groupConj_one]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
