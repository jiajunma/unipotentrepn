import CombUnipotent.Analysis.CartanPatch

/-!
# Singular images from a single regular patch

Only the regular target must be measurable. Nullity is proved for the
outer measure of the exceptional image, which may overlap itself.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Chart

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableEq G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Chart G E) (μ : Measure E) (w : E → ℝ)

theorem volume_null (S : Set G) (h : μ (P.D ∩ P.F ⁻¹' S) = 0) :
    P.volumeForm μ w S = 0 := by
  rw [volumeForm,← map_comap_subtypeVal P.domain,Measure.map_map P.forward measurable_subtypeVal]
  rw [show P.F ∘ (Subtype.val : P.D → E) = P.D.domRestrict P.F from rfl,
    P.embedding.map_apply,(MeasurableEmbedding.subtypeVal P.domain).comap_apply]
  apply withDensity_absolutelyContinuous
  refine measure_mono_null ?_ h
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x.property,hx⟩

variable [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]

theorem singular_local (hn : μ P.exceptional = 0) (g : G) :
    P.volumeForm μ w ((fun y ↦ g * y) ⁻¹' (P.Z '' P.exceptional)) = 0 := by
  let T := P.exceptional ∩ (fun x ↦ g⁻¹ * P.Z x) ⁻¹' (P.F '' P.D)
  have hT : μ T = 0 := measure_mono_null inter_subset_left hn
  apply P.volume_null
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    μ (P.regular g⁻¹) hT)
  rintro x ⟨hx,z,hz,he⟩
  change P.Z z = g * P.F x at he
  have hz' : g⁻¹ * P.Z z = P.F x := by rw [he,inv_mul_cancel_left]
  refine ⟨z,⟨hz,?_⟩,?_⟩
  · change g⁻¹ * P.Z z ∈ P.F '' P.D
    exact hz'.symm ▸ mem_image_of_mem _ hx
  · rw [change,hz',P.read hx]

variable [TopologicalSpace G] [IsTopologicalGroup G] [LindelofSpace G] [MeasurableMul G]
    (dg : Measure G) [dg.IsMulLeftInvariant] {c : ℝ≥0∞}

theorem singular (hn : μ P.exceptional = 0) (ho : IsOpen (P.F '' P.D)) (he : P.D.Nonempty)
    (h : dg.restrict (P.F '' P.D) = c • P.volumeForm μ w) :
    dg (P.Z '' P.exceptional) = 0 := by
  let V := fun g : G ↦ (fun x ↦ g⁻¹ * x) ⁻¹' (P.F '' P.D)
  have hv (g : G) : IsOpen (V g) := ho.preimage (continuous_const.mul continuous_id)
  have hs : (univ : Set G) ⊆ ⋃ g, V g := by
    obtain ⟨u,hu⟩ := he.image P.F
    intro x _
    exact mem_iUnion.mpr ⟨x*u⁻¹,show (x*u⁻¹)⁻¹ * x ∈ P.F '' P.D by simpa using hu⟩
  obtain ⟨s,hc,hs⟩ := isLindelof_univ.elim_countable_subcover V hv hs
  have : Countable s := hc.to_subtype
  have h₀ (g : G) : dg ((P.Z '' P.exceptional) ∩ V g) = 0 := by
    rw [← measure_preimage_mul dg g,preimage_inter]
    have e : (fun x ↦ g * x) ⁻¹' V g = P.F '' P.D := by
      ext x
      simp [V]
    rw [e,← Measure.restrict_apply' P.target,h,smul_apply,P.singular_local μ w hn g,
      smul_zero]
  refine measure_mono_null ?_ (measure_iUnion_null (fun g : s ↦ h₀ g))
  intro x hx
  obtain ⟨g,hg,hgx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact mem_iUnion.mpr ⟨⟨g,hg⟩,hx,hgx⟩

end BMSZ.Analysis.Polar.Chart
