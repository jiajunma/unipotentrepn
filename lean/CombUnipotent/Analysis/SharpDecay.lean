import CombUnipotent.Analysis.SharpMargins

/-! # An exponential bound uniform over the two chambers -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {a b D E : ℝ} {S T : Signature}

theorem mixed_left {n m : ℕ} (x : Coord n) (y : Coord m) :
    mixed x y ≤ moment x + moment y + mass x := by
  simpa using mixed_bound x y (b := 1) (d := 0) zero_le_one le_rfl

theorem mixed_right {n m : ℕ} (x : Coord n) (y : Coord m) :
    mixed x y ≤ moment x + moment y + mass y := by
  have eq : mixed x y = mixed y x := by
    rw [mixed,mixed,Finset.sum_comm]
    simp only [min_comm]
  rw [eq,add_comm (moment x)]
  exact mixed_left y x

theorem mixed_min {n m : ℕ} (x : Coord n) (y : Coord m) :
    mixed x y ≤ moment x + moment y + min (mass x) (mass y) := by
  rw [← min_add_add_left]
  exact le_min (mixed_left x y) (mixed_right x y)

theorem gap {d e : ℝ} (hd : 0 < d) (he : 0 < e) (hj : b < d + e) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      -e*x - d*y + b * min x y ≤ -ε*(x+y) := by
  let ε := min (min d e) ((d + e - b)/2)
  have hε : 0 < ε := lt_min (lt_min hd he) (half_pos (sub_pos.mpr hj))
  have hd' : ε ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have he' : ε ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have ht : ε ≤ (d+e-b)/2 := min_le_right _ _
  refine ⟨ε,hε,?_⟩
  intro x y hx hy
  have hu : 0 ≤ min x y := le_min hx hy
  have he₀ := mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr (min_le_left x y))
  have hd₀ := mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr (min_le_right x y))
  linarith only [he₀,hd₀,mul_le_mul_of_nonneg_right ht hu]

theorem Margins.decay (h : Margins S T a b D E) (ha : 0 < a) (hb : 0 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Pair S T, logRate S T a b D E z ≤ -ε*(mass z.1 + mass z.2) := by
  obtain ⟨hd,he,hs⟩ := h.rates ha hb
  obtain ⟨ε,hε,hu⟩ := gap hd he hs
  refine ⟨ε,hε,fun z ↦ ?_⟩
  refine le_trans ?_ (hu _ _ (mass_nonneg _) (mass_nonneg _))
  rw [neg_mul,active_mass,active_mass]
  unfold logRate
  linarith only [mul_le_mul_of_nonneg_left (mixed_min z.1 z.2) hb,
    mul_nonneg hb (moment_nonneg z.1)]

theorem kernel_le (S T : Signature) (a b D E : ℝ) (z : Pair S T) :
    kernel S T a b D E z ≤ exp (logRate S T a b D E z) :=
  mul_le_of_le_one_right (exp_pos _).le (le_trans
    (mul_le_of_le_one_left (jac_nonneg _ _) (jac_le _ _)) (jac_le _ _))

end BMSZ.Analysis.Sharp
