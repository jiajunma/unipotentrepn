import CombUnipotent.Analysis.SphericalRootsUnimodular
import CombUnipotent.Analysis.RegularPlaneCoordinates
import CombUnipotent.Analysis.PositiveCriteria

/-! # The split line from its Iwasawa coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}

/-- A transitive translation coordinate on G/K with no metric hypothesis. -/
structure Line (K : Subgroup G) where
  t : G → ℝ
  cont : Continuous t
  a : ℝ → G
  continuous : Continuous a
  unit : a 0 = 1
  shift : ∀ r x, t (a r*x) = r + t x
  read : ∀ r (k : K), t (a r*k) = r
  cover : ∀ x, ∃ k : K, x = a (t x) * k

namespace Line
variable (F : Line K) (dg : Measure G) [dg.IsHaarMeasure]

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem t_one : F.t 1 = 0 := by
  simpa [F.unit] using F.read 0 1

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem surj : Function.Surjective F.t :=
  fun t ↦ ⟨F.a t * (↑(1 : K) : G),F.read _ _⟩

omit [MeasurableSpace G] [BorelSpace G] in
theorem proper [CompactSpace K] (U : Set ℝ) (hu : IsCompact U) : IsCompact (F.t ⁻¹' U) := by
  have he : F.t ⁻¹' U = (fun p : ℝ × K ↦ F.a p.1 * p.2) '' (U ×ˢ Set.univ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := F.cover x
      exact ⟨(F.t x,k),⟨hx,Set.mem_univ _⟩,hk.symm⟩
    · rintro ⟨⟨r,k⟩,h,rfl⟩
      simpa only [Set.mem_preimage,F.read] using h.1
  rw [he]
  exact (hu.prod isCompact_univ).image
    ((F.continuous.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd))

theorem haar [CompactSpace K] : (dg.map F.t).IsAddHaarMeasure where
  lt_top_of_isCompact U hu := by
    rw [Measure.map_apply F.cont.measurable hu.measurableSet]
    exact (F.proper _ hu).measure_lt_top
  map_add_left_eq_self r := by
    rw [Measure.map_map (show Measurable (r + ·) by fun_prop) F.cont.measurable,
      show (r + ·) ∘ F.t = F.t ∘ (F.a r * ·) from funext fun x ↦ (F.shift r x).symm,
      ← Measure.map_map F.cont.measurable (measurable_const_mul _),map_mul_left_eq_self]
  open_pos U hu hne := by
    rw [Measure.map_apply F.cont.measurable hu.measurableSet]
    exact (hu.preimage F.cont).measure_pos dg (hne.preimage F.surj) |>.ne'

theorem interval [CompactSpace K] : ∃ c : ℝ≥0, 0 < c ∧ ∀ x y,
    dg (F.t ⁻¹' Set.uIcc x y) = c * ENNReal.ofReal |y-x| := by
  have : (dg.map F.t).IsAddHaarMeasure := F.haar dg
  refine ⟨addHaarScalarFactor (dg.map F.t) volume,addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    fun x y ↦ ?_⟩
  conv_lhs =>
    rw [← Measure.map_apply F.cont.measurable measurableSet_uIcc,
      isAddLeftInvariant_eq_smul (dg.map F.t) volume]
  rw [smul_apply,
    show Set.uIcc x y = Set.Icc (min x y) (max x y) from rfl,volume_Icc,max_sub_min_eq_abs]
  rfl

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem action (g x : G) : F.t (g * F.a (F.t x)) = F.t (g*x) := by
  obtain ⟨k,hk⟩ := F.cover x
  obtain ⟨l,hl⟩ := F.cover (g * F.a (F.t x))
  conv_rhs => rw [hk,← mul_assoc,hl,mul_assoc,← Subgroup.coe_mul,F.read]

include dg in
theorem expansive [CompactSpace K] (g x y : G) : |F.t y - F.t x| ≤ |F.t (g*y) - F.t (g*x)| := by
  have hs : F.t ⁻¹' Set.uIcc (F.t x) (F.t y) ⊆
      (g * ·) ⁻¹' (F.t ⁻¹' Set.uIcc (F.t (g*x)) (F.t (g*y))) := by
    intro z hz
    let f (r : ℝ) := F.t (g⁻¹ * F.a r)
    have hc : Continuous f := F.cont.comp (continuous_const.mul F.continuous)
    have he (u : G) : f (F.t (g*u)) = F.t u := by
      unfold f
      rw [F.action,inv_mul_cancel_left]
    change F.t z ∈ Set.uIcc _ _ at hz
    rw [← he x,← he y] at hz
    obtain ⟨u,hu,h⟩ := intermediate_value_uIcc hc.continuousOn hz
    have hv := congrArg (fun r ↦ F.t (g * F.a r)) h
    change F.t (g * F.a (F.t (g⁻¹ * F.a u))) = F.t (g * F.a (F.t z)) at hv
    rw [F.action,F.action,mul_inv_cancel_left] at hv
    have ht : F.t (F.a u) = u := by simpa using F.read u 1
    rw [ht] at hv
    rw [hv] at hu
    exact hu
  obtain ⟨c,hc,hh⟩ := F.interval dg
  have h := measure_mono (μ := dg) hs
  rw [measure_preimage_mul,hh,hh,ENNReal.mul_le_mul_iff_right (by exact_mod_cast hc.ne')
    ENNReal.coe_ne_top,ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h
  exact h

def axial [CompactSpace K] : RegularPlane.Axis G where
  t := F.t
  cont := F.cont
  proper := F.proper
  shift := fun r ↦ ⟨F.a r,F.shift r⟩
  dist g x := by
    have h := F.expansive dg g⁻¹ g x
    have k := F.expansive dg g (g⁻¹*g) (g⁻¹*x)
    rw [mul_inv_cancel_left,mul_inv_cancel_left,inv_mul_cancel,F.t_one,sub_zero] at k
    rw [inv_mul_cancel,F.t_one,sub_zero] at h
    exact le_antisymm k h

end Line
end BMSZ.Analysis.Positive.ClassicalRoots
