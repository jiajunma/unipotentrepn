import CombUnipotent.Analysis.Joint
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating the radial majorant

On the interval [-T,T] we keep the full length of the interval. Outside it we
translate a fixed integrable function to each endpoint. This keeps the polynomial
at the critical exponent, even when a whole interval maximizes the exponent.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory Set Filter

variable {n : ℕ} {d T : ℝ}

def atom (k : ℕ) (d x : ℝ) := (1 + |x|) ^ k * exp (-d * |x|)

theorem atom_nonneg (k : ℕ) (d x : ℝ) : 0 ≤ atom k d x := by
  unfold atom
  positivity

theorem atom_integrable (k : ℕ) (hd : 0 < d) : Integrable (atom k d) := by
  have h : IntegrableOn (fun x : ℝ ↦ x ^ k * exp (-d * x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p := 1) (s := (k : ℝ)) (by linarith [(Nat.cast_nonneg (α := ℝ) k)]) one_pos hd
  have hp : IntegrableOn (atom k d) (Ioi 0) := by
    refine ((((integrable_indicator_iff measurableSet_Ioi).mpr h).comp_add_right 1).const_mul
      (exp d)).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx' := mem_Ioi.mp hx
    simp only [indicator_of_mem (show x + 1 ∈ Ioi (0 : ℝ) from by
      rw [mem_Ioi]; linarith), atom, abs_of_pos hx']
    rw [add_comm x 1, mul_left_comm, ← exp_add]
    ring_nf
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, atom, abs_neg, neg_preimage, neg_Iio, neg_zero]
  exact hp

/-- The integral of this envelope is affine in the cutoff T. -/
def envelope (k : ℕ) (d T x : ℝ) :=
  (Icc (-T) T).indicator (1 : ℝ → ℝ) x + atom k d (x - T) + atom k d (x + T)

theorem envelope_nonneg (k : ℕ) (d T x : ℝ) : 0 ≤ envelope k d T x :=
  add_nonneg (add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (atom_nonneg _ _ _)) (atom_nonneg _ _ _)

private theorem interval_integrable (T : ℝ) :
    Integrable ((Icc (-T) T).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (C := (1 : ℝ)) measure_Icc_lt_top.ne)

theorem envelope_integrable (k : ℕ) (hd : 0 < d) (T : ℝ) : Integrable (envelope k d T) :=
  ((interval_integrable T).add ((atom_integrable k hd).comp_sub_right T)).add
    ((atom_integrable k hd).comp_add_right T)

theorem integral_envelope (k : ℕ) (hd : 0 < d) (hT : 0 ≤ T) :
    (∫ x, envelope k d T x) = 2 * T + 2 * ∫ x, atom k d x := by
  have h := atom_integrable k hd
  simp only [envelope]
  rw [integral_add, integral_add (interval_integrable T) (h.comp_sub_right T),
    integral_indicator_one measurableSet_Icc, volume_real_Icc, max_eq_left (by linarith),
    integral_sub_right_eq_self, integral_add_right_eq_self]
  · ring
  · exact (interval_integrable T).add (h.comp_sub_right T)
  · exact h.comp_add_right T

theorem envelope_bound (k : ℕ) (d : ℝ) (hT : 0 ≤ T) (x : ℝ) :
    (1 + |x|) ^ k * exp (-d * max (|x| - T) 0) ≤ (1 + T) ^ k * envelope k d T x := by
  have hu := atom_nonneg k d (x - T)
  have hv := atom_nonneg k d (x + T)
  by_cases h : |x| ≤ T
  · rw [max_eq_right (by linarith : |x| - T ≤ 0), mul_zero, exp_zero]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by unfold envelope; rw [indicator_of_mem (abs_le.mp h : x ∈ Icc (-T) T), Pi.one_apply]
          linarith) zero_le_one (by positivity)
  have h' : 0 ≤ |x| - T := by linarith
  rw [max_eq_left h']
  have hle : 1 + |x| ≤ (1 + T) * (1 + (|x| - T)) := by nlinarith [mul_nonneg hT h']
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle k)
    (exp_pos _).le).trans ?_
  rw [mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold envelope
  rw [indicator_of_notMem (mt (show x ∈ Icc (-T) T → |x| ≤ T from abs_le.mpr) h),
    zero_add]
  rcases le_total 0 x with hx | hx
  · rw [show |x| - T = |x - T| by
      rw [abs_of_nonneg hx] at h' ⊢; exact (abs_of_nonneg h').symm]
    exact le_add_of_nonneg_right hv
  · rw [show |x| - T = |x + T| by
      rw [abs_of_nonpos hx] at h' ⊢; rw [abs_of_nonpos (by linarith)]; ring]
    exact le_add_of_nonneg_left hu

def poly (k : ℕ) (t : Coord n) := (1 + mass t) ^ k

theorem poly_nonneg (k : ℕ) (t : Coord n) : 0 ≤ poly k t :=
  pow_nonneg (add_nonneg zero_le_one (mass_nonneg _)) _

theorem poly_le_prod (k : ℕ) (t : Coord n) :
    poly k t ≤ ∏ i, (1 + |t i|) ^ k := by
  rw [Finset.prod_pow]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (mass_nonneg _))
  unfold mass
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hs := Finset.sum_nonneg (s := s) (f := fun j ↦ |t j|) (fun _ _ ↦ abs_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left ih (abs_nonneg (t i)), mul_nonneg (abs_nonneg (t i)) hs]

/-- A polynomial times a strictly decreasing product exponential is integrable
over the full coordinate space, including the zero-dimensional case. -/
theorem poly_exp_integrable (k : ℕ) (hd : 0 < d) (n : ℕ) :
    Integrable (fun t : Coord n ↦ poly k t * exp (-d * mass t)) := by
  have h : Integrable (fun t : Coord n ↦ ∏ i, atom k d (t i)) :=
    Integrable.fintype_prod (μ := fun _ ↦ volume) (f := fun _ ↦ atom k d)
      (fun _ ↦ atom_integrable k hd)
  apply h.mono'
  · unfold poly mass
    exact Continuous.aestronglyMeasurable (by fun_prop)
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (poly_nonneg _ _) (exp_pos _).le)]
  simp only [atom, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (poly_le_prod k t) (exp_pos _).le

def radial (k : ℕ) (d T : ℝ) (r : Coord n) :=
  poly k r * exp (-d * excess T r)

def radialConst (k n : ℕ) (d : ℝ) := (2 + 2 * ∫ x, atom k d x) ^ n

theorem radialConst_pos (k n : ℕ) (d : ℝ) : 0 < radialConst k n d := by
  have h := integral_nonneg (μ := volume) (atom_nonneg k d)
  unfold radialConst
  positivity

/-- Independent of the target tuple. The growth polynomial has degree at most
(k+1)n where n is the rank being integrated out. -/
theorem radial_integral (k n : ℕ) (hd : 0 < d) (hT : 0 ≤ T) :
    Integrable (radial (n := n) k d T) ∧
      (∫ r : Coord n, radial k d T r) ≤ radialConst k n d * (1 + T) ^ ((k + 1) * n) := by
  let f (x : ℝ) := (1 + T) ^ k * envelope k d T x
  have hi : Integrable f := (envelope_integrable k hd T).const_mul _
  have hip : Integrable (fun r : Coord n ↦ ∏ i, f (r i)) :=
    Integrable.fintype_prod (μ := fun _ ↦ volume) (f := fun _ ↦ f) (fun _ ↦ hi)
  have h (r : Coord n) : radial k d T r ≤ ∏ i, f (r i) := by
    refine (mul_le_mul_of_nonneg_right (poly_le_prod k r) (exp_pos _).le).trans ?_
    rw [excess, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ envelope_bound k d hT _)
  have hr : Integrable (radial (n := n) k d T) := by
    refine hip.mono' ?_ (Eventually.of_forall fun r ↦ ?_)
    · unfold radial poly excess mass
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [Real.norm_of_nonneg (show 0 ≤ radial k d T r from
        mul_nonneg (poly_nonneg _ _) (exp_pos _).le)]
      exact h r
  refine ⟨hr, (integral_mono hr hip h).trans ?_⟩
  rw [integral_fintype_prod_volume_eq_pow f, Fintype.card_fin, radialConst, pow_mul, ← mul_pow]
  apply pow_le_pow_left₀ (integral_nonneg (fun x ↦
    mul_nonneg (by positivity) (envelope_nonneg k d T x)))
  rw [integral_const_mul, integral_envelope k hd hT, pow_succ]
  have hA := integral_nonneg (μ := volume) (atom_nonneg k d)
  have hp : 0 ≤ (1 + T) ^ k := by positivity
  nlinarith [mul_nonneg hp (mul_nonneg hT hA)]

end BMSZ.Analysis
