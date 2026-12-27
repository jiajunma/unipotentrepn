import CombUnipotent.Analysis.PrincipalModelPair
import CombUnipotent.Analysis.PrincipalModelModular

/-!
# Normalized induction, the spherical function and duality
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model
open MeasureTheory Real BMSZ.Analysis.Positive

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} {D : Frame B K} (R : Roots D)
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (dk : Measure K)
  [IsProbabilityMeasure dk]

namespace Frame

omit [IsTopologicalGroup G] in
theorem detects [dk.IsOpenPosMeasure] (f : C(K,ℂ)) (hf : f ≠ 0) :
    0 < (pair dk f (star f)).re := by
  have h : pair dk f (star f) = ((∫ k, ‖f k‖ ^ 2 ∂dk : ℝ) : ℂ) := by
    rw [pair_apply,← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun k ↦ by
      simp [Complex.mul_conj,Complex.normSq_eq_norm_sq]))
  rw [h,Complex.ofReal_re]
  obtain ⟨k,hk⟩ : ∃ k, f k ≠ 0 := by
    by_contra! h₀
    exact hf (ContinuousMap.ext h₀)
  exact (f.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _)
      (x := k) (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))

omit [IsTopologicalGroup G] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem dual_mem {M : Subgroup K} {f : C(K,ℂ)} (hf : f ∈ sections M) : star f ∈ sections M :=
  fun m k ↦ congrArg star (hf m k)

end Frame

namespace Roots

variable [MeasurableSpace B] [BorelSpace B] [LocallyCompactSpace B]

include R in
omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem normalization (x : G) (q : Quat) (hq : size q = 1) :
    D.weight x * ‖det (exp (D.height x) • q)‖⁻¹ = exp (1 * D.height x) ∧
    D.weight x * ‖det (exp (D.height x) • q)‖ = exp (5 * D.height x) := by
  have h : ‖det (exp (D.height x) • q)‖ = exp (2 * D.height x) := by
    rw [← inv_inv ‖_‖,det_unit q hq,← exp_neg]
    ring_nf
  rw [R.half,h,← exp_neg,← exp_add,← exp_add]
  constructor <;> ring_nf

include R in
omit [CompactSpace K] [IsProbabilityMeasure dk] in
theorem xi (r : Coord 1) :
    (D.projection dk).xi r = D.sphericalFunction dk (D.a (r 0)) := by
  unfold Projection.xi ANCoordinates.sphericalFunction
  simp_rw [R.half]
  rfl

include R in
omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem product (d : ℝ) (g : G) (f h : C(K,ℂ)) (k : K) :
    D.translate d g f k * D.translate (6-d) g h k =
      D.weight (k*g)^2 • (f (D.κ (k*g)) * h (D.κ (k*g))) := by
  simp only [Frame.translate,ContinuousMap.coe_mk,Frame.extend,D.weight_sq,R.modulus,
    Frame.height,Complex.real_smul]
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,← exp_add]
  ring_nf

variable [SecondCountableTopology K] [SecondCountableTopology B]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G)
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [dk.IsHaarMeasure]

include R dg in
theorem invariant_real (d : ℝ) (g : G) (f h : C(K,ℂ)) (L : ℂ →L[ℝ] ℝ) :
    L (Frame.pair dk (D.translate d g f) (D.translate (6-d) g h)) = L (Frame.pair dk f h) := by
  have : R.haar.IsHaarMeasure := R.isHaar
  rw [Frame.pair_apply,Frame.pair_apply,← L.integral_comp_comm (Frame.integrable_prod dk _ _),
    ← L.integral_comp_comm (Frame.integrable_prod dk _ _)]
  simp_rw [R.product,map_smul,smul_eq_mul]
  exact D.jacobian dg R.haar dk g (fun k ↦ L (f k * h k))
    (L.continuous.comp (f.continuous.mul h.continuous))

include R dg in
theorem invariant_pair (d : ℝ) (g : G) (f h : C(K,ℂ)) :
    Frame.pair dk (D.translate d g f) (D.translate (6-d) g h) = Frame.pair dk f h :=
  Complex.ext (R.invariant_real dk dg d g f h Complex.reCLM)
    (R.invariant_real dk dg d g f h Complex.imCLM)

include R dg in
theorem dual (g : G) (f h : C(K,ℂ)) :
    Frame.pair dk (D.translate 1 g f) h = Frame.pair dk f (D.translate 5 g⁻¹ h) := by
  have a := R.invariant_pair dk dg 1 g f (D.translate 5 g⁻¹ h)
  rw [show (6:ℝ)-1 = 5 by norm_num,← D.translate_mul,mul_inv_cancel,D.translate_one] at a
  exact a

end Roots
end BMSZ.Analysis.Principal.Model
