import CombUnipotent.Theory.JAMSExpEstimate
import CombUnipotent.Theory.JAMSExpEstimateProofs
import CombUnipotent.Theory.JAMSExpEstimateIdentities

/-! # Exponential growth and the two boundary coefficients -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Filter Topology

/-- The constant can depend on the function. The exponent will be common
to all the coefficients of a fixed representation. -/
def ExpBound (a : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (a * t)

/-- The contracting root on the positive chamber. -/
def b (t : ℝ) : ℂ := Real.exp (-2 * t)

variable {a c : ℝ} {f g : ℝ → ℂ}

theorem ExpBound.mono (hf : ExpBound a f) (hac : a ≤ c) : ExpBound c f := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC, fun t ht ↦ (h t ht).trans (relax_exponent a c C t hac hC ht)⟩

theorem ExpBound.primitive (hg : ExpBound a g) (ha : 0 < a)
    (hd : ∀ t, HasDerivAt f (g t) t) : ExpBound a f := by
  obtain ⟨C, hC, h⟩ := hg
  exact ⟨‖f 0‖ + C / a, by positivity, integrate_growth f g a C ha hC hd h⟩

theorem ExpBound.remainder (hg : ExpBound (-a) g) (ha : 0 < a)
    (hd : ∀ t, HasDerivAt f (g t) t) :
    ∃ A : ℂ, ExpBound (-a) (fun t ↦ f t - A) := by
  obtain ⟨C, hC, h⟩ := hg
  have he := decaying_increment f g a C ha hC hd h
  obtain ⟨A, hA⟩ := integer_limit f _ (exponential_decay a (C / a) ha) he
  exact ⟨A, C / a, by positivity, fun t ht ↦
    pass_increment_to_limit f A hA t _ (fun s hts ↦ he t s ht hts)⟩

theorem ExpBound.tends (hf : ExpBound (-a) f) (ha : 0 < a) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := hf
  exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono h) (exponential_decay a C ha)

theorem b_square (t : ℝ) : b t ^ 2 = (Real.exp (-4 * t) : ℂ) := by
  rw [b, pow_two, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem radial_bound (z : ℂ) (hf : ExpBound a f) (hg : ExpBound a g) :
    ExpBound (a - 2) (fun t ↦ 4 * z * (b t * f t) - 4 * (b t ^ 2 * g t)) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨4 * ‖z‖ * C + 4 * D, by positivity, fun t ht ↦ ?_⟩
  have hf' : ‖b t * f t‖ ≤ C * Real.exp ((a - 2) * t) :=
    weighted_shift a 2 C t _ (hf t ht)
  have hg' : ‖b t ^ 2 * g t‖ ≤ D * Real.exp ((a - 2) * t) := by
    rw [b_square]
    exact (weighted_shift a 4 D t _ (hg t ht)).trans
      (relax_exponent (a - 4) (a - 2) D t (by linarith) hD ht)
  rw [add_mul, mul_assoc (4 * ‖z‖), mul_assoc 4 D]
  exact scaled_difference z _ _ _ _ hf' hg'

variable {V : Type*} (Y D : V → ℝ → ℂ) (E : V → V) (z : ℂ)
  (hY : ∀ v t, HasDerivAt (Y v) (D v t) t)
  (hD : ∀ v t, HasDerivAt (D v)
    (4 * z * (b t * Y (E v) t) - 4 * (b t ^ 2 * Y (E (E v)) t)) t)

include hY hD in
theorem improve (n : ℕ) (hg : ∀ v, ExpBound (2 * (n : ℝ) + 1/2) (Y v)) :
    ∀ v, ExpBound (1/2) (Y v) := by
  induction n with
  | zero => simpa using hg
  | succ n ih =>
    apply ih
    intro v
    have hr := radial_bound z (hg (E v)) (hg (E (E v)))
    rw [show 2 * (↑(n + 1) : ℝ) + 1/2 - 2 = 2 * n + 1/2 by push_cast; ring] at hr
    exact (hr.primitive (by positivity) (hD v)).primitive (by positivity) (hY v)

include hY hD in
/-- At the repeated exponent every coefficient has an affine leading term.
The derivative and the value have the same exponential error bound. -/
theorem asymptotic (hg : ∃ a : ℝ, ∀ v, ExpBound a (Y v)) (v : V) :
    ∃ A B : ℂ, ExpBound (-(3/2)) (fun t ↦ D v t - A) ∧
      ExpBound (-(3/2)) (fun t ↦ Y v t - (t : ℂ) * A - B) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨n, hn⟩ := exists_nat_ge a
  have hu := improve Y D E z hY hD n (fun u ↦ (ha u).mono (by
    linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hr := radial_bound z (hu (E v)) (hu (E (E v)))
  rw [show (1/2 : ℝ) - 2 = -(3/2) by norm_num] at hr
  obtain ⟨A, hA⟩ := hr.remainder (by norm_num) (hD v)
  obtain ⟨B, hB⟩ := hA.remainder (by norm_num) (affine_derivative _ _ A (hY v))
  exact ⟨A, B, hA, hB⟩

end BMSZ.Theory.Paper.JAMS.RankTwo
