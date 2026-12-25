import CombUnipotent.Analysis.Joint
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniform bound for oscillator coefficients in a Schrödinger model

The standard Cartan normal form supplies a dilation and a scalar of absolute
value one. We prove the estimate on the Schwartz space, including continuity of
the two compact-uniform seminorms, and compute the weight sum for the dual pair.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory Finset
open scoped SchwartzMap

variable {n m l : ℕ}

/-- Sum of the nonnegative symplectic parameters, with multiplicities. The
last two terms pair the nonzero weights on one side with zero weights on
the other. `c` is 1 over the reals and 2 over the quaternions. -/
def weightSum (c N N' : ℝ) (t : Coord n) (r : Coord m) :=
  c ^ 2 * (∑ i, ∑ j, (|t i + r j| + |t i - r j|)) +
    c * (N' - 2 * c * m) * mass t + c * (N - 2 * c * n) * mass r

theorem weightSum_joint (c N N' : ℝ) (t : Coord n) (r : Coord m) :
    -(weightSum c N N' t r) / 2 = joint (c / 2) (c ^ 2) N N' t r := by
  simp only [weightSum, joint, mixed, mass, paired_weights, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A compact family of linear operators with jointly continuous evaluation
can be absorbed in a single continuous seminorm. -/
theorem compact_uniform {E K : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalSpace K] [CompactSpace K]
    (p : Seminorm ℝ E) (hp : Continuous p)
    (A : K → E →ₗ[ℝ] E) (hA : Continuous fun z : E × K ↦ A z.2 z.1) :
    ∃ q : Seminorm ℝ E, Continuous q ∧ ∀ k x, p (A k x) ≤ q x := by
  let f := fun k ↦ p.comp (A k)
  have hb : BddAbove (Set.range f) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    exact (isCompact_range (show Continuous fun i ↦ p (A i x) from
      hp.comp (hA.comp (continuous_const.prodMk continuous_id)))).bddAbove
  refine ⟨⨆ k, f k, ?_, fun k x ↦ (le_ciSup hb k) x⟩
  have h := isCompact_univ.continuous_sSup
    (f := fun x k ↦ p (A k x)) (hp.comp hA)
  simp only [Set.image_univ] at h
  change Continuous fun x ↦ (⨆ i, f i) x
  simp_rw [Seminorm.iSup_apply hb]
  exact h

abbrev Model (l : ℕ) := 𝓢(Coord l, ℂ)

/-- The continuous L¹ seminorm on the model. -/
def lOne (l : ℕ) : Seminorm ℝ (Model l) :=
  (normSeminorm ℝ _).comp (SchwartzMap.toLpCLM ℝ ℂ 1 volume).toLinearMap

theorem continuous_lOne (l : ℕ) : Continuous (lOne l) :=
  (SchwartzMap.continuous_toLp (E := Coord l) (F := ℂ) (p := 1) (μ := volume)).norm

theorem lOne_apply (v : Model l) : lOne l v = ∫ x, ‖v x‖ :=
  SchwartzMap.norm_toLp_one

/-- Diagonal dilation. For the estimate below only continuity of this change
of variables is needed. -/
def dilate (w x : Coord l) : Coord l := fun i ↦ exp (-w i) * x i

def schrodinger (w : Coord l) (z : ℂ) (u v : Model l) (x : Coord l) : ℂ :=
  z * (exp (-(∑ i, w i) / 2) : ℝ) * u (dilate w x) * star (v x)

/-- Integrability and the L∞–L¹ estimate for any diagonal parameters. -/
theorem schrodinger_bound (w : Coord l) {z : ℂ} (hz : ‖z‖ = 1) (u v : Model l) :
    Integrable (schrodinger w z u v) ∧
    ‖∫ x, schrodinger w z u v x‖ ≤ exp (-(∑ i, w i) / 2) *
      SchwartzMap.seminorm ℝ 0 0 u * lOne l v := by
  let C := exp (-(∑ i, w i) / 2) * SchwartzMap.seminorm ℝ 0 0 u
  have hm (x : Coord l) : ‖schrodinger w z u v x‖ ≤ C * ‖v x‖ := by
    simp only [schrodinger, norm_mul, hz, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le, norm_star]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (SchwartzMap.norm_le_seminorm ℝ u _) (exp_pos _).le) (norm_nonneg _)
  have hmeas : Continuous (schrodinger w z u v) := by
    have h : Continuous (dilate w) := continuous_pi fun i ↦
      continuous_const.mul (continuous_apply i)
    exact (continuous_const.mul (u.continuous.comp h)).mul v.continuous.star
  have hi := (v.integrable (μ := volume)).norm.const_mul C
  have hf := hi.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hm)
  refine ⟨hf, (norm_integral_le_integral_norm _).trans
    ((integral_mono hf.norm hi hm).trans_eq ?_)⟩
  rw [integral_const_mul, lOne_apply]

/-- Lemma 6.8 in normal form. No uniform estimate on matrix coefficients is
assumed. The only numerical input is the list of Cartan parameters. -/
theorem oscillator_bound {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (A : K → Model l →ₗ[ℝ] Model l)
    (hA : Continuous fun p : Model l × K ↦ A p.2 p.1) :
    ∃ P Q : Seminorm ℝ (Model l), Continuous P ∧ Continuous Q ∧
      ∀ {c N N' : ℝ} (t : Coord n) (r : Coord m) (w : Coord l)
        (_ : ∑ i, w i = weightSum c N N' t r) (z : ℂ) (_ : ‖z‖ = 1)
        (k k' : K) (u v : Model l),
      ‖∫ x, schrodinger w z (A k u) (A k' v) x‖ ≤
        exp (joint (c / 2) (c ^ 2) N N' t r) * P u * Q v := by
  obtain ⟨P, hp, hpk⟩ := compact_uniform _ (SchwartzMap.continuous_seminorm 0 0) A hA
  obtain ⟨Q, hq, hqk⟩ := compact_uniform _ (continuous_lOne l) A hA
  refine ⟨P, Q, hp, hq, ?_⟩
  intro c N N' t r w hw z hz k k' u v
  refine (schrodinger_bound w hz _ _).2.trans ?_
  rw [hw, weightSum_joint]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hpk k u) (exp_pos _).le)
    (hqk k' v) (apply_nonneg _ _) (mul_nonneg (exp_pos _).le (apply_nonneg _ _))

end BMSZ.Analysis
