import CombUnipotent.Analysis.SphericalRootsCenter

/-! # Unimodularity in every rank, including the split orthogonal plane -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K]
  {C : Triangular.Chart B (w o)} {D : ANCoordinates B K}
  {O : Opposite C K M L}

theorem dual_zero {r : ℕ} {ξ : Coord r →L[ℝ] ℝ} (h : dual ξ = 0) (t : Coord r) : ξ t = 0 := by
  conv_lhs => rw [← Finset.univ_sum_single t]
  rw [_root_.map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have ht : (Pi.single i (t i) : Coord r) = t i • point i := by
    rw [point,← Pi.single_smul,smul_eq_mul,mul_one]
  rw [ht,map_smul,show ξ (point i) = 0 from congrFun h i,smul_zero]

theorem Expression.compact_preimage (E : Expression D O) (χ : G → ℝ)
    (hc : Continuous χ) (hm : ∀ x y, χ (x*y) = χ x + χ y) (h : ∃ x, χ x ≠ 0) :
    IsCompact (χ ⁻¹' Metric.closedBall 0 1) := by
  let ξ := restriction C χ hc hm
  have hn : dual ξ ≠ 0 := by
    obtain ⟨x,hx⟩ := h
    exact fun e ↦ hx ((read_character C χ hm D hc x).trans (dual_zero e _))
  obtain ⟨hr,hem⟩ := common_kernel o (E.root_zero hc hm) hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change ξ (point i) ≠ 0 at hi
  let f (y : ℝ) := (y / ξ (point i)) • point i
  have ht (t) : f (ξ t) = t := by
    have he : t = t i • point i := by
      ext j
      have he : i = j := Fin.ext (by omega)
      simp [point,he]
    conv_lhs => arg 1; rw [he]
    unfold f
    rw [map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hi,← he]
  let g := fun p : ℝ × K ↦ axis C (f p.1) * p.2
  have hg : Continuous g :=
    ((axis_cont C).comp ((continuous_fst.div_const _).smul continuous_const)).mul
      (continuous_subtypeVal.comp continuous_snd)
  refine IsCompact.of_isClosed_subset
    (((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_univ (X := K))).image hg)
    (Metric.isClosed_closedBall.preimage hc) ?_
  intro x hx
  refine ⟨(χ x,D.κ x),⟨hx,Set.mem_univ _⟩,?_⟩
  have hb : C.axis (C.H (D.β x)) = D.β x := by
    have e := C.split.apply_symm_apply (D.β x)
    exact (congrArg C.split (show (C.H (D.β x),0) = C.split.symm (D.β x) from
      Prod.ext rfl (Subsingleton.elim _ _))).trans e
  change (C.axis (f (χ x)) : G) * D.κ x = x
  rw [read_character C χ hm D hc x,← show ξ = restriction C χ hc hm from rfl,ht,hb,D.reconstruct]

variable (dg : Measure G) [dg.IsHaarMeasure] [LocallyCompactSpace G]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem scalar_one {f : G → G} (hf : Measurable f) {c : ℝ≥0∞} (h : dg.map f = c • dg)
    {s : Set G} (hs : IsCompact s) (hn : s ∈ 𝓝 (1 : G)) (he : f ⁻¹' s = s) : c = 1 := by
  have hm : c * dg s = 1 * dg s := by
    rw [one_mul,← smul_eq_mul,← smul_apply,← h,Measure.map_apply hf hs.measurableSet,he]
  exact (ENNReal.mul_left_inj (measure_pos_of_mem_nhds dg hn).ne' hs.measure_lt_top.ne).mp hm

theorem inversion [dg.IsMulRightInvariant] : dg.IsInvInvariant := by
  obtain ⟨s,hs,hn⟩ := exists_compact_mem_nhds (1 : G)
  have ht : IsCompact (s ∩ Inv.inv ⁻¹' s) :=
    hs.inter_right (hs.isClosed.preimage (continuous_id'.inv))
  have hu : s ∩ Inv.inv ⁻¹' s ∈ 𝓝 (1 : G) :=
    inter_mem hn (continuousAt_inv.preimage_mem_nhds (by simpa))
  have h := isMulLeftInvariant_eq_smul dg.inv dg
  have he : Inv.inv ⁻¹' (s ∩ Inv.inv ⁻¹' s) = s ∩ Inv.inv ⁻¹' s := by
    ext x
    simp [and_comm]
  have hc := scalar_one dg continuous_inv.measurable h ht hu he
  constructor
  rw [h,ENNReal.coe_eq_one.mp hc,one_smul]

include dg in
theorem Expression.unimodular (E : Expression D O) (x : G) : modularCharacter x = 1 := by
  let χ (g : G) := log (modularCharacter g)
  have hp (g : G) : 0 < (modularCharacter g : ℝ) := modularCharacterFun_pos g
  have hc : Continuous χ := (ANCoordinates.modular_continuous dg).log fun g ↦ (hp g).ne'
  have hm (u v : G) : χ (u*v) = χ u + χ v := by
    simp only [χ,map_mul,NNReal.coe_mul,log_mul (hp u).ne' (hp v).ne']
  by_cases hz : χ x = 0
  · exact NNReal.coe_injective (by simpa [χ,exp_log (hp x)] using congrArg exp hz)
  have hs := E.compact_preimage χ hc hm ⟨x,hz⟩
  have hn : χ ⁻¹' Metric.closedBall 0 1 ∈ 𝓝 (1 : G) := by
    apply hc.continuousAt.preimage_mem_nhds
    rw [show χ 1 = 0 by simp [χ]]
    exact Metric.closedBall_mem_nhds _ one_pos
  have he : (fun y ↦ x⁻¹ * y * x) ⁻¹' (χ ⁻¹' Metric.closedBall 0 1) =
      χ ⁻¹' Metric.closedBall 0 1 := by
    ext y
    simp only [Set.mem_preimage,conj χ hm]
  have h : dg.map (fun y ↦ x⁻¹ * y * x) = (modularCharacter x : ℝ≥0∞) • dg := by
    change _ = modularCharacterFun x • dg
    rw [← map_right_mul_eq_modularCharacterFun_smul]
    exact (Measure.map_map (measurable_mul_const x) (measurable_const_mul x⁻¹)).symm.trans
      (by rw [map_mul_left_eq_self])
  exact ENNReal.coe_eq_one.mp (scalar_one dg (by fun_prop) h hs hn he)

namespace Coordinates
variable (P : Coordinates R B K M L n z)

include P in
theorem right : dg.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    rw [isMulLeftInvariant_eq_smul (dg.map (· * g)) dg,
      ← modularCharacterFun_eq_haarScalarFactor dg]
    change modularCharacter g • dg = dg
    rw [P.expression.unimodular dg,one_smul]

include P in
theorem inv : dg.IsInvInvariant := by
  have := P.right dg
  exact inversion dg

end Coordinates
end BMSZ.Analysis.Positive.ClassicalRoots
