import CombUnipotent.Theory.JAMSSeriesIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-! # The last two levels and their vanishing boundary estimate -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology

theorem series_boundary_vanishes {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] (I :
    ℕ → V → ℝ) (hp : ∀ n x, 0 ≤ I n x) (hi : CompactRapidDecay I) {d : ℝ} (hd : 0 ≤ d) (S : Set V)
    (hS : IsCompact S) :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 0) ∧ ∀ (n : ℕ) (x : V), x ∈ S → d * (((n:ℝ)+1)^2 * (I n x+I
      (n+1) x)) ≤ f n := by
  obtain ⟨f, hf, hu⟩ := compact_boundary_decay hi hp (fun _ : Unit ↦ (id : V → V)) (fun _ ↦ continuous_id) 2 hd S hS
  refine ⟨f, hf, fun n x hx ↦ ?_⟩
  simpa using hu n x hx

theorem series_equal_limits {u v d : ℕ → ℝ} {x y t : ℝ} (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto
    v atTop (𝓝 y)) (hd : Tendsto d atTop (𝓝 0)) (hb : ∀ n, |u n - v n| ≤ d n * |t|) :
    x = y := by
  have h : |x - y| ≤ 0 * |t| :=
    le_of_tendsto_of_tendsto' (hu.sub hv).abs (hd.mul tendsto_const_nhds) hb
  rw [zero_mul] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

theorem series_factor_combine (p q n : ℕ) {M : ℝ} (hM : 0 ≤ M) (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hu : ladderFactor p q (n+1) ≤ (((max p q : ℕ):ℝ)+1)^2 * ((n:ℝ)+1)^2) :
    2*M*((p:ℝ)*(q:ℝ)*X + ladderFactor p q (n+1)*Y) ≤ (2*M*((p:ℝ)*(q:ℝ)+(((max p q : ℕ):ℝ)+1)^2))
      * (((n:ℝ)+1)^2 * (X+Y)) := by
  have h1 : 1 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have u : (p:ℝ)*q ≤ ((p:ℝ)*(q:ℝ)+(((max p q : ℕ):ℝ)+1)^2) * ((n:ℝ)+1)^2 := by
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_mul_of_one_le_right (by positivity) h1)
  have w : ladderFactor p q (n+1) ≤ ((p:ℝ)*(q:ℝ)+(((max p q : ℕ):ℝ)+1)^2) * ((n:ℝ)+1)^2 :=
    hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))
  rw [mul_assoc (2*M), ← mul_assoc ((p:ℝ)*(q:ℝ)+(((max p q : ℕ):ℝ)+1)^2), mul_add (((p:ℝ)*(q:ℝ)+(((max p q : ℕ):ℝ)+1)^2) * ((n:ℝ)+1)^2)]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right u hx) (mul_le_mul_of_nonneg_right w hy)) (by positivity)

theorem series_factor_upper (p q n : ℕ) :
    ladderFactor p q (n+1) ≤ (((max p q : ℕ):ℝ)+1)^2 * ((n:ℝ)+1)^2 := by
  have hp : (p:ℝ) ≤ ((max p q : ℕ):ℝ) := by exact_mod_cast le_max_left p q
  have hq : (q:ℝ) ≤ ((max p q : ℕ):ℝ) := by exact_mod_cast le_max_right p q
  unfold ladderFactor ladderWeight
  rw [← mul_pow]
  simp only [Nat.cast_add, Nat.cast_one]
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (max p q)) (Nat.cast_nonneg (α:=ℝ) n)
  rw [pow_two]
  apply mul_le_mul <;> nlinarith [Nat.cast_nonneg (α:=ℝ) p, Nat.cast_nonneg (α:=ℝ) q, Nat.cast_nonneg (α:=ℝ) n]

theorem series_integral_estimate {G : Type} [MeasurableSpace G] (μ : Measure G) (C : Set G) (hm :
    MeasurableSet C) (f X Y : G → ℝ) (d : ℝ) (hX : IntegrableOn X C μ) (hY : IntegrableOn Y C μ)
    (hb : ∀ g ∈ C, |f g| ≤ d*(X g + Y g)) :
    |∫ g in C, f g ∂μ| ≤ d * ((∫ g in C, X g ∂μ) + ∫ g in C, Y g ∂μ) := by
  rw [← integral_add hX hY, ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((Integrable.add hX hY).const_mul d)
  filter_upwards [ae_restrict_mem hm] with g hg
  rw [Real.norm_eq_abs]
  exact hb g hg

theorem series_mvt_bound (f df : ℝ → ℝ) (h : ∀ s, HasDerivAt f (df s) s) (t : ℝ) (d : ℝ) (hb : ∀ s
    ∈ Set.uIcc 0 t, |df s| ≤ d) :
    |f t - f 0| ≤ d * |t| := by
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := df) (C := d)
    (fun s _ ↦ (h s).hasDerivWithinAt) (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hb s hs)
    (convex_uIcc 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Real.norm_eq_abs, sub_zero] using b

theorem series_pair_boundary {V : Type} [AddCommGroup V] [Module ℂ V] {B : Positive.Form V} (hp : ∀
    x, Positive.Nonnegative (B x x)) {M : ℝ} (hM : 0 ≤ M) (c : ℂ) (hc : ‖c‖ ≤ M) (x y : V) :
    |(conj c * B x y + c * B y x).re| ≤ 2*M*((B x x).re + (B y y).re) := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, RCLike.norm_conj, two_mul, add_mul]
  apply add_le_add
  · exact mul_le_mul hc (positive_mixed_norm hp x y) (norm_nonneg _) hM
  · rw [add_comm (B x x).re]
    exact mul_le_mul hc (positive_mixed_norm hp y x) (norm_nonneg _) hM

theorem series_pair_collect {p q : ℕ} {M : ℝ} (hM : 0 ≤ M) (X : ℝ) (Y Z : Fin p → Fin q → ℝ) (hz :
    ∀ i j, |Z i j| ≤ 2*M*(X+Y i j)) :
    |∑ i, ∑ j, Z i j| ≤ 2*M*((p:ℝ)*(q:ℝ)*X + ∑ i, ∑ j, Y i j) := by
  calc
    _ ≤ ∑ i, ∑ j, 2*M*(X+Y i j) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hz i j)
    _ = _ := by simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end BMSZ.Theory.Paper.JAMS
