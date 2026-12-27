import CombUnipotent.Analysis.SphericalUpper

/-!
# The conull open orbit determines its measure

The geometric hypothesis is an open embedding of L × B into G by
(l,b) ↦ b ι(l)⁻¹ with conull image. Its coordinate measure follows
from invariance and uniqueness of Haar measure, as for global coordinates.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory MeasureTheory.Measure Topology

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B : Subgroup G} [LocallyCompactSpace B]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology B] [SecondCountableTopology L]
  (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (db : Measure B) [db.IsHaarMeasure] (dl : Measure L) [dl.IsHaarMeasure]

namespace Orbit
def coordinate (B : Subgroup G) (i : L →* G) (z : L × B) := (z.2 : G) * (i z.1)⁻¹
variable (i : L →* G) (ho : IsOpenEmbedding (coordinate B i))
  (hf : ∀ᵐ x ∂dg, x ∈ Set.range (coordinate B i))

omit [TopologicalSpace G] [TopologicalSpace L]
  [LocallyCompactSpace B] [LocallyCompactSpace L] [IsTopologicalGroup G]
  [IsTopologicalGroup L] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology B] [SecondCountableTopology L] in
theorem equivariant (p z : L × B) :
    coordinate B i (p*z) = (p.2 : G) * coordinate B i z * (i p.1)⁻¹ := by
  simp only [coordinate, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul, mul_inv_rev,
    mul_assoc]

include ho hf

omit [LocallyCompactSpace B] [LocallyCompactSpace L] [IsTopologicalGroup G]
  [IsTopologicalGroup L] [SecondCountableTopology L] [dg.IsHaarMeasure]
  [dg.IsMulRightInvariant] in
theorem full : (dg.comap (coordinate B i)).map (coordinate B i) = dg := by
  rw [ho.measurableEmbedding.map_comap, restrict_eq_self_of_ae_mem hf]

omit [LocallyCompactSpace B] [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem invariant : IsMulLeftInvariant (dg.comap (coordinate B i)) where
  map_mul_left_eq_self p := by
    apply ho.measurableEmbedding.map_injective
    have h : coordinate B i ∘ (p * ·) =
        (· * (i p.1)⁻¹) ∘ ((p.2 : G) * ·) ∘ coordinate B i :=
      funext fun z ↦ equivariant i p z
    rw [Measure.map_map ho.continuous.measurable (measurable_const_mul p), h,
      ← Measure.map_map (measurable_mul_const _)
        ((measurable_const_mul _).comp ho.continuous.measurable),
      ← Measure.map_map (measurable_const_mul _) ho.continuous.measurable,
      full dg i ho hf, map_mul_left_eq_self, map_mul_right_eq_self]

omit [LocallyCompactSpace B] [LocallyCompactSpace L] [SecondCountableTopology L] in
theorem haar : IsHaarMeasure (dg.comap (coordinate B i)) where
  toIsMulLeftInvariant := invariant dg i ho hf
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.comap' dg ho.continuous
    ho.measurableEmbedding
  open_pos U hU h := by
    rw [ho.measurableEmbedding.comap_apply]
    exact (ho.isOpenMap U hU).measure_ne_zero _ (h.image _)

theorem open_haar [T2Space L] [T2Space G] (hi : Continuous i) :
    OpenHaar dg db (dl.map (fun x ↦ (i x)⁻¹)) := by
  let c := coordinate B i
  let μ := dg.comap c
  have : IsHaarMeasure μ := haar dg i ho hf
  let ν := dl.prod db
  let r := haarScalarFactor μ ν
  have hr : 0 < r := haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨(r : ℝ), hr, ?_⟩
  have he : μ = r • ν := isMulLeftInvariant_eq_smul_of_innerRegular μ ν
  have h : μ.map c = dg := full dg i ho hf
  rw [he, Measure.map_smul _ ho.continuous.aemeasurable] at h
  let p (z : G × B) := (z.2 : G) * z.1
  have hp : Measurable p :=
    ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst).measurable
  have hmi : Measurable (fun x ↦ (i x)⁻¹) := hi.inv.measurable
  have h₁ := Measure.map_prod_map dl db hmi measurable_id
  rw [Measure.map_id] at h₁
  change _ = _ • Measure.map p _
  rw [← h, h₁, Measure.map_map hp (hmi.prodMap measurable_id)]
  simp only [ENNReal.ofReal_coe_nnreal, Measure.coe_nnreal_smul]
  rfl

end Orbit
end BMSZ.Analysis.Positive
