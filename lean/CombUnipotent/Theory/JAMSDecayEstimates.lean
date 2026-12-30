import CombUnipotent.Theory.JAMSDecayRelative
import CombUnipotent.Theory.JAMSDecayCompact

/-! # A common relative estimate and an integrable majorant at all polynomial heights -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant
open BMSZ.Analysis.OpenCell.Induction Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

theorem common_relative_weight {ι : Type} [Fintype ι] {H : Type} [Group H] (h : ι → ℝ → H) (w : H →
    ℝ) (hw : ∀ x, 0 ≤ w x) (hrel : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, |w (h i t * x) - w
    x| ≤ C * |t| * w x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ∀ x, |w (h i t * x) - w x| ≤ C * |t| * w x := by
  choose C hc hC using hrel
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ ↦ hc i), ?_⟩
  have hall := Filter.eventually_all.mpr hC
  filter_upwards [hall] with t ht
  intro i x
  exact (ht i x).trans (relative_common_bound C hc i t _ (hw x))

theorem inverse_line_estimate {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B :
    H →* (D →L[ℝ] D)) (h : ℝ → H) (hi : ∀ t, h (-t) = (h t)⁻¹) (C : ℝ) (hC : 0 ≤ C) (hF : ∀ᶠ t in 𝓝
    (0 : ℝ), ∀ x, |Packing.size B (h t * x) - Packing.size B x| ≤ C * |t| * Packing.size B x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, |inverseSize B 1 (h t * x) - inverseSize B 1 x| ≤ C * |t| *
      inverseSize B 1 x := by
  have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ))
  filter_upwards [hn.eventually hF] with t ht
  intro x
  rw [hi, abs_neg] at ht
  have h0 := size_reverse_relative B (h t) x ht
  simpa only [inverseSize, pow_one] using
    inverse_relative (Packing.size_pos B (h t * x)) (Packing.size_pos B x) h0

theorem inverse_power_growth {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B : H
    →* (D →L[ℝ] D)) (L : H → ℝ) (A : ℝ) (hA : 0 ≤ A) (hL : ∀ x, 0 ≤ L x) (hB : ∀ x, L x ≤
    Packing.size B x * A) (n k : ℕ) (x : H) :
    inverseSize B (n+1+k) x * L x ^ k ≤ inverseSize B (n+1) x * A ^ k := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hL x) (hB x) k) (inverse_size_positive B (n+1+k) x).le).trans_eq
  rw [mul_pow, ← mul_assoc, inverse_size_drop_growth]

theorem inverse_power_integrable {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [FiniteDimensional ℝ D] [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] (B : H →* (D →L[ℝ] D)) (μ : Measure H) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] [SFinite μ] (hp : IsProperMap (Packing.graph B)) (L : H → ℝ) (hL
    : Continuous L) (A : ℝ) (hA : 0 ≤ A) (hpos : ∀ x, 0 ≤ L x) (n k : ℕ) (hi : Integrable
    (inverseSize B n) μ) (hw : ∀ x, inverseSize B (n+1+k) x ^ 2 * L x ^ (2*k) ≤ A ^ (2*k) *
    inverseSize B n x) :
    Integrable (fun x ↦ inverseSize B (n+1+k) x ^ 2 * L x ^ (2*k)) μ := by
  apply (hi.const_mul (A ^ (2 * k))).mono'
    (inverse_size_weight_continuous B hp L hL (n + 1 + k) k).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hpos x) _))]
  exact hw x

theorem inverse_power_square {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B : H
    →* (D →L[ℝ] D)) (L : H → ℝ) (A : ℝ) (hA : 0 ≤ A) (hL : ∀ x, 0 ≤ L x) (n k : ℕ) (x : H) (h :
    inverseSize B (n+1+k) x * L x ^ k ≤ inverseSize B (n+1) x * A ^ k) :
    inverseSize B (n+1+k) x ^ 2 * L x ^ (2*k) ≤ A ^ (2*k) * inverseSize B n x := by
  have hi := (inverse_size_positive B (n + 1 + k) x).le
  have hs := pow_le_pow_left₀ (mul_nonneg hi (pow_nonneg (hL x) k)) h 2
  have he (a b : ℝ) : (a * b ^ k) ^ 2 = a ^ 2 * b ^ (2 * k) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
  rw [he, he] at hs
  refine hs.trans ?_
  calc
    inverseSize B (n + 1) x ^ 2 * A ^ (2 * k) =
        A ^ (2 * k) * inverseSize B (n + 1) x ^ 2 := by
      exact mul_comm _ _
    _ ≤ A ^ (2 * k) * inverseSize B n x :=
      mul_le_mul_of_nonneg_left (inverse_size_power_bound B n x) (pow_nonneg hA _)

theorem inverse_size_decay {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [FiniteDimensional ℝ D] (B : H →* (D →L[ℝ] D)) (hp : IsProperMap
    (Packing.graph B)) (m : ℕ) (hm : 0 < m) :
    Tendsto (inverseSize B m) (Filter.cocompact H) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [(inverse_size_compact B hp hm hε).compl_mem_cocompact] with x hx
  change ¬ ε ≤ inverseSize B m x at hx
  rw [Real.dist_eq, sub_zero, abs_of_pos (inverse_size_positive B m x)]
  exact not_le.mp hx

theorem regular_difference_norm {D : Type} [NormedRing D] [NormedAlgebra ℝ D] (T : D →L[ℝ] D) (A :
    D) (ht : ∀ y, T y = A*y) :
    ‖T - 1‖ ≤ ‖A - 1‖ := by
  have h : T - 1 = ContinuousLinearMap.mul ℝ D (A - 1) := by
    apply ContinuousLinearMap.ext
    intro y
    change T y - y = (A - 1) * y
    rw [ht, sub_mul, one_mul]
  rw [h]
  exact ContinuousLinearMap.opNorm_mul_apply_le ℝ D _

theorem relative_power_line {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B : H
    →* (D →L[ℝ] D)) (h : ℝ → H) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, |inverseSize B 1
    (h t * x) - inverseSize B 1 x| ≤ C * |t| * inverseSize B 1 x) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, |inverseSize B m (h t * x) - inverseSize B m x| ≤ C
      * |t| * inverseSize B m x := by
  induction m with
  | zero =>
      refine ⟨0, le_rfl, ?_⟩
      simp [inverseSize]
  | succ m ih =>
      obtain ⟨D0, hD0, hd⟩ := ih
      refine ⟨2 * D0 + C, by positivity, ?_⟩
      filter_upwards [hf, hd, relative_small_time C] with t ht hm hs
      intro x
      have hp := (inverse_size_positive B 1 (h t * x)).le
      have hq := (inverse_size_positive B 1 x).le
      have hr := inverse_relative_twice hq hs (ht x)
      have hi := hm x
      rw [← inverse_size_single_power B m, ← inverse_size_single_power B m] at hi
      have hz := power_relative_step hp hq hr m (ht x) hi
      rw [inverse_size_single_power, inverse_size_single_power] at hz
      rw [add_mul, mul_assoc]
      exact hz

theorem signed_height_bound {cv : Bool} {s : Signs} (x : Unitary cv s) :
    BMSZ.Theory.Paper.JAMS.height unitaryMatrix x ≤ Packing.size (signedRegular (cv, s)) x * (1
      + (((s.1+s.2) : ℕ) : ℝ) * (((s.1+s.2) : ℕ) : ℝ) * (2 * ‖(1 : Signature.Sq (cv, s))‖)) := by
  have h := Packing.size_one (signedRegular (cv, s)) x
  unfold BMSZ.Theory.Paper.JAMS.height
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin (s.1 + s.2)) _ ↦
      Finset.sum_le_sum (s := Finset.univ)
        (fun (j : Fin (s.1 + s.2)) _ ↦ signed_coordinate_bound x i j))
  refine (add_le_add h hs).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem size_line_estimate {H D : Type} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D] (B : H
    →* (D →L[ℝ] D)) (h : ℝ → H) (hi : ∀ t, h (-t) = (h t)⁻¹) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᶠ t in 𝓝
    (0 : ℝ), ‖B (h t) - 1‖ ≤ C * |t|) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, |Packing.size B (h t * x) - Packing.size B x| ≤ C * |t| *
      Packing.size B x := by
  filter_upwards [size_both_times B h C hf] with t ht
  intro x
  have hu : 0 ≤ C * |t| := mul_nonneg hC (abs_nonneg t)
  have hi' := ht.2
  rw [hi] at hi'
  exact size_translate_pair B (h t) x (C * |t|)
    (size_translate_forward B (h t) x (C * |t|) hu ht.1)
    (size_translate_inverse B (h t) x (C * |t|) hu hi')

theorem signed_graph_of_units (g : GroupLabel) (hu : IsProperMap (fun x : Signature.group g ↦
    x.val.1)) :
    IsProperMap (Packing.graph (signedRegular g)) := by
  have h := (Units.isClosedEmbedding_embedProduct (α := Signature.Sq g)).isProperMap.comp hu
  erw [← signed_units_pair g] at h
  exact isProperMap_of_comp_of_t2 (signed_graph_continuous g) (signed_pair_evaluation g) h

end BMSZ.Theory.Paper.JAMS
