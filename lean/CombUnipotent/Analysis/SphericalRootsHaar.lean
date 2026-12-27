import CombUnipotent.Analysis.SphericalRootsOpposite

/-! # Haar measure on the opposite nilradical extended by the compact centralizer -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Opposite
open RootDensity Real MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {B K M L : Subgroup G} {C : Triangular.Chart B (w o)}
  (O : Opposite C K M L) (dm : Measure M) [dm.IsHaarMeasure] [IsProbabilityMeasure dm]

def dl : Measure L := (dm.prod volume).map O.split

instance : (O.dl dm).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map _ O.split
  open_pos U hU h := by
    rw [dl,Measure.map_apply O.split.continuous.measurable hU.measurableSet]
    exact (hU.preimage O.split.continuous).measure_ne_zero _
      (h.preimage O.split.surjective)
  map_mul_left_eq_self l := by
    ext S hs
    let f : L → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator hs
    have he (ν : Measure L) : ν S = ∫⁻ x, f x ∂ν := by
      rw [show f = _ from rfl,lintegral_indicator hs,setLIntegral_const,one_mul]
    have hm : Measurable fun x ↦ f (l * O.split x) :=
      hf.comp (continuous_const.mul O.split.continuous).measurable
    have hn : Measurable fun x ↦ f (O.split x) := hf.comp O.split.continuous.measurable
    rw [he,he (O.dl dm),lintegral_map hf (measurable_const_mul l),dl,
      lintegral_map (f := fun x ↦ f (l*x)) (hf.comp (measurable_const_mul l)) O.split.continuous.measurable,
      lintegral_map hf O.split.continuous.measurable,lintegral_prod _ hm.aemeasurable,
      lintegral_prod _ hn.aemeasurable]
    rw [← lintegral_mul_left_eq_self (fun m ↦ ∫⁻ x, f (O.split (m,x))) (O.split.symm l).1]
    refine lintegral_congr fun m ↦ ?_
    obtain ⟨g,hg,ht⟩ := O.translate l m
    simp_rw [ht]
    exact hg.lintegral_comp (show Measurable (fun x ↦ f (O.split ((O.split.symm l).1*m,x))) from
      hn.comp (measurable_const.prodMk measurable_id'))

def law : Measure G := (O.dl dm).map (fun l : L ↦ (l : G)⁻¹)

omit [T2Space G] [SecondCountableTopology G] [dm.IsHaarMeasure] [IsProbabilityMeasure dm] in
theorem law_eq : O.law dm = (dm.prod volume).map
    (fun p : M × Coord n ↦ O.element p.2 * (p.1 : G)⁻¹) := by
  rw [law,dl,Measure.map_map (show Measurable (fun l : L ↦ (l : G)⁻¹) from continuous_subtypeVal.inv.measurable) O.split.continuous.measurable]
  apply congrArg (fun f ↦ Measure.map f _)
  ext1 p
  rcases p with ⟨m,x⟩
  simp only [Function.comp_apply,O.read,mul_inv_rev,inv_inv,element]

variable [LocallyCompactSpace B]
  (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (db : Measure B) [db.IsHaarMeasure]

omit [IsProbabilityMeasure dm] in
theorem open_haar [CompactSpace M]
    (ho : IsOpenEmbedding (Orbit.coordinate B L.subtype))
    (hf : ∀ᵐ x ∂dg, x ∈ Set.range (Orbit.coordinate B L.subtype)) :
    OpenHaar dg db (O.law dm) := by
  have : LocallyCompactSpace L := O.split.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology B := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Orbit.open_haar dg db (O.dl dm) L.subtype ho hf continuous_subtypeVal

omit [dm.IsHaarMeasure] [IsProbabilityMeasure dm] in
theorem flag (ho : IsOpenEmbedding (Orbit.coordinate B L.subtype)) (A : Model C K z) : ∀ᵐ x ∂O.law dm, A.adjoint.flag x := by
  have : SecondCountableTopology L := Topology.IsInducing.subtypeVal.secondCountableTopology
  have h : MeasurableEmbedding (fun l : L ↦ (l : G)⁻¹) :=
    by simpa only [Function.comp_def,Orbit.coordinate,Subgroup.coe_one,one_mul,Subgroup.coe_subtype]
        using ho.measurableEmbedding.comp (measurableEmbedding_prod_mk_right (1 : B))
  apply h.ae_map_iff.mpr
  refine ae_of_all _ fun l ↦ ?_
  obtain ⟨k,hk⟩ := O.limit l
  exact A.flag_of_tendsto hk

end BMSZ.Analysis.Positive.ClassicalRoots.Opposite
