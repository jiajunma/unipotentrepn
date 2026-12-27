import CombUnipotent.Analysis.WeakRegular

/-!
# Dyadic powers and the CHH support exponent

The constants in the upper bounds are allowed to depend on p. First fix p
and pass to infinity along the dyadic powers. Only then let p decrease to 2.
-/

namespace BMSZ.Analysis.Positive
open Filter Topology

theorem chh_dyadic {t : ℝ} {f : ℕ → ℝ}
    (ht : 0 < t) (h0 : 0 < f 0) (h1 : f 1 ≥ t * f 0)
    (hs : ∀ n, f n ^ 2 ≤ f 0 * f (2*n)) (k : ℕ) :
    f 0 * t ^ (2^k) ≤ f (2^k) := by
  induction k with
  | zero => simpa only [pow_zero,pow_one,mul_comm (f 0)] using h1
  | succ k ih =>
    rw [pow_succ' (2 : ℕ)]
    apply le_of_mul_le_mul_left _ h0
    calc
      _ = (f 0 * t ^ (2^k)) ^ 2 := by rw [pow_mul']; ring
      _ ≤ f (2^k) ^ 2 := pow_le_pow_left₀ (by positivity) ih _
      _ ≤ _ := hs _

theorem chh_geometric {t e C : ℝ} {f : ℕ → ℝ}
    (ht : 0 < t) (he : 0 ≤ e) (h0 : 0 < f 0) (h1 : f 1 ≥ t * f 0)
    (hs : ∀ n, f n ^ 2 ≤ f 0 * f (2*n)) (h : ∀ n, |f n| ≤ C * e^n) :
    t ≤ e := by
  by_contra! hlt
  have hl : Tendsto (fun k : ℕ ↦ C * (e/t)^(2^k : ℕ)) atTop (𝓝 (C * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg he ht.le)
      ((div_lt_one ht).mpr hlt)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))).const_mul C
  rw [mul_zero] at hl
  apply h0.not_ge
  refine ge_of_tendsto hl (Eventually.of_forall fun k ↦ ?_)
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (chh_dyadic ht h0 h1 hs k).trans ((le_abs_self _).trans (h _))

theorem chh_sequence {t A B e : ℝ} {f : ℕ → ℝ}
    (ht : 0 < t) (hA : 1 ≤ A) (hB : 1 ≤ B) (he : 0 ≤ e)
    (h0 : 0 < f 0) (h1 : f 1 ≥ t * f 0) (hs : ∀ n, f n ^ 2 ≤ f 0 * f (2*n))
    (h : ∀ p : ℝ, 2 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      |f n| ≤ C * e^n * (A * B^n)^(1/2 - 1/p)) :
    t ≤ e := by
  have hA' : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hB' : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hc : ContinuousAt (fun p : ℝ ↦ e * B ^ (1/2 - 1/p)) 2 := by
    apply continuousAt_const.mul
    apply continuousAt_const.rpow
    · exact continuousAt_const.sub (continuousAt_const.div continuousAt_id (by norm_num))
    · exact Or.inl hB'.ne'
  have hl : Tendsto (fun p : ℝ ↦ e * B ^ (1/2 - 1/p)) (𝓝[>] 2) (𝓝 e) := by
    simpa only [sub_self,Real.rpow_zero,mul_one] using
      (hc.tendsto.mono_left (nhdsWithin_le_nhds (a := (2 : ℝ)) (s := Set.Ioi 2)))
  apply ge_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨C,_,hC⟩ := h p hp
  refine chh_geometric (C := C * A^(1/2 - 1/p)) ht (by positivity) h0 h1 hs ?_
  intro n
  refine (hC n).trans_eq ?_
  rw [Real.mul_rpow hA'.le (pow_nonneg hB'.le _),mul_pow,Real.rpow_pow_comm hB'.le]
  ring

end BMSZ.Analysis.Positive
