import CombUnipotent.Analysis.QuotientDualReproduce
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A reproducing matrix coefficient for a compact cyclic vector

A reproducing scalar function of finite translation span alone is not enough
for the two cyclicity assertions. We need a coefficient of the form
k ↦ L (π(k⁻¹) v), with this particular vector v. Write the identity on
its orbit span as a sum of rank-one maps, and translate the output vector
of each summand back to v by right Haar invariance. This works with arbitrary
multiplicities, with a disconnected group and with any Haar normalization.
-/

noncomputable section
namespace BMSZ.Howe
open MeasureTheory Module

variable {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]
  (π : K →* (E →L[ℂ] E)) (v : E)

def orbit (π : K →* (E →L[ℂ] E)) (v : E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun k ↦ π k v)

theorem orbit_mem (k : K) : π k v ∈ orbit π v :=
  Submodule.subset_span (Set.mem_range_self k)

theorem self_mem_orbit : v ∈ orbit π v := by
  have h := orbit_mem π v 1
  rw [map_one] at h
  exact h

theorem orbit_stable (a : K) {z} (h : z ∈ orbit π v) : π a z ∈ orbit π v := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨k, rfl⟩ := h
    simpa only [map_mul, mul_apply_eq_comp] using orbit_mem π v (a*k)
  | zero => rw [map_zero]; exact (orbit π v).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (orbit π v).add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact (orbit π v).smul_mem a hx

theorem finite_coefficient [FiniteDimensional ℂ (orbit π v)] (L : Dual ℂ E) :
    Analysis.QuotientDual.FiniteKernel (fun k ↦ L (π k⁻¹ v)) := by
  let U := orbit π v
  let R : Dual ℂ U →ₗ[ℂ] (K → ℂ) :=
    ⟨⟨fun P k ↦ P ⟨_, orbit_mem π v k⁻¹⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range R)
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  refine ⟨L.comp ((π a⁻¹).toLinearMap.comp U.subtype), ?_⟩
  funext k
  change L (π a⁻¹ (π k⁻¹ v)) = L (π (k*a)⁻¹ v)
  rw [mul_inv_rev, map_mul, mul_apply_eq_comp]

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space E] [ContinuousSMul ℂ E]
  [FiniteDimensional ℂ (orbit π v)]
  (hc : Continuous fun k ↦ π k v)

include hc in
theorem continuous_coefficient (L : Dual ℂ E) :
    Continuous fun k ↦ L (π k⁻¹ v) :=
  (L.comp (orbit π v).subtype).continuous_of_finiteDimensional.comp
    ((hc.comp continuous_inv).subtype_mk fun k ↦ orbit_mem π v k⁻¹)

include hc in
theorem continuous_orbit {z} (hz : z ∈ orbit π v) :
    Continuous fun k ↦ π k z := by
  induction hz using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, rfl⟩ := h
    simpa only [Function.comp_def, Pi.mul_apply, id_eq, map_mul, mul_apply_eq_comp] using
      hc.comp (continuous_id.mul (continuous_const (y := a)))
  | zero => simp only [map_zero]; exact continuous_const
  | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
  | smul a x _ hx => simp only [map_smul]; exact continuous_const.smul hx

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulRightInvariant]

include hc in
theorem translate_coefficient (D : Dual ℂ E) {w : E} (hw : w ∈ orbit π v) :
    ∃ L : Dual ℂ E, ∀ M : E →L[ℂ] ℂ,
      (∫ k, D (π k⁻¹ v) * M (π k w) ∂μ) = ∫ k, L (π k⁻¹ v) * M (π k v) ∂μ := by
  have hi (F : Dual ℂ E) (M : E →L[ℂ] ℂ) {z} (hz : z ∈ orbit π v) :
      Integrable (fun k ↦ F (π k⁻¹ v) * M (π k z)) μ := by
    have c := continuous_orbit π v hc hz
    exact ((continuous_coefficient π v hc F).mul
      (M.continuous.comp c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  induction hw using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, rfl⟩ := h
    refine ⟨D.comp (π a).toLinearMap, fun M ↦ ?_⟩
    rw [← integral_mul_right_eq_self (μ := μ)
      (fun k ↦ (D.comp (π a).toLinearMap) (π k⁻¹ v) * M (π k v)) a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change _ = D (π a (π (k*a)⁻¹ v)) * M (π (k*a) v)
    rw [← mul_apply_eq_comp (π a), ← map_mul, mul_inv_rev, mul_inv_cancel_left,
      map_mul, mul_apply_eq_comp]
  | zero => exact ⟨0, fun M ↦ by simp⟩
  | add x y hx hy ax ay =>
    obtain ⟨L, hl⟩ := ax
    obtain ⟨R, hr⟩ := ay
    refine ⟨L + R, fun M ↦ ?_⟩
    simp only [map_add, LinearMap.add_apply, mul_add, add_mul]
    rw [integral_add (hi D M hx) (hi D M hy), hl M, hr M,
      integral_add (hi L M (self_mem_orbit π v)) (hi R M (self_mem_orbit π v))]
  | smul a x _ ih =>
    obtain ⟨L, he⟩ := ih
    refine ⟨a • L, fun M ↦ ?_⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    simp_rw [mul_left_comm (D _) a, integral_const_mul, he]

include hc in
/-- The same coefficient reproduces the vector for every continuous test. -/
theorem reproducing_coefficient [NeZero μ] :
    ∃ L : Dual ℂ E, ∀ M : E →L[ℂ] ℂ,
      M v = ∫ k, L (π k⁻¹ v) * M (π k v) ∂μ := by
  let U := orbit π v
  let b := finBasis ℂ U
  choose D hD using fun i ↦ (b.coord i).exists_extend (p := U)
  choose L hL using fun i ↦ translate_coefficient π v hc μ (D i) (b i).property
  let c : ℂ := μ.real Set.univ
  have hn : c ≠ 0 := Complex.ofReal_ne_zero.mpr measureReal_univ_pos.ne'
  refine ⟨c⁻¹ • ∑ i, L i, fun M ↦ ?_⟩
  have ht (k : K) : (∑ i, D i (π k⁻¹ v) * M (π k (b i).val)) = M v := by
    let z : U := ⟨_, orbit_mem π v k⁻¹⟩
    have he (i) : D i (π k⁻¹ v) = b.repr z i := DFunLike.congr_fun (hD i) z
    let T := M.toLinearMap.comp ((π k).toLinearMap.comp U.subtype)
    have h := congrArg T (b.sum_repr z)
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simp_rw [he]
    refine h.trans ?_
    change M (π k (π k⁻¹ v)) = M v
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hi (F : Dual ℂ E) (u : E) (hu : Continuous fun k ↦ π k u) :
      Integrable (fun k ↦ F (π k⁻¹ v) * M (π k u)) μ :=
    ((continuous_coefficient π v hc F).mul
      (M.continuous.comp hu)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu (i) : Continuous fun k ↦ π k (b i).val :=
    continuous_orbit π v hc (b i).property
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, mul_assoc, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ ↦ hi (L i) v hc)]
  simp_rw [← hL]
  rw [← integral_finsetSum _ (fun i _ ↦ hi (D i) _ (hu i))]
  simp_rw [ht, integral_const, Complex.real_smul]
  exact (inv_mul_cancel_left₀ hn _).symm

end BMSZ.Howe
