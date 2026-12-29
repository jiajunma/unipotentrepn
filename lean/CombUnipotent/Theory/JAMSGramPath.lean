import CombUnipotent.Theory.JAMSPositivePower

/-! # The path from the identity to the Gram matrix on a unitary group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.PolarPath

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A Hermitian path that preserves the metric has determinant one.
The square equation alone would not distinguish the two possible signs. -/
theorem det_one_path (J : Matrix ι ι ℂ) (hj : J * J = 1) (p : ℝ → Matrix ι ι ℂ)
    (ha : ∀ s t, p (s + t) = p s * p t) (hm : ∀ t, p t * J * p t = J) (t : ℝ) :
    (p t).det = 1 := by
  have he : p t = p (t / 2) * p (t / 2) := by rw [← ha, add_halves]
  rw [he, Matrix.det_mul, ← pow_two]
  exact preserving_det_square _ J (hm _) hj

/-- The same additive path reaches the Gram matrix at time one and
normalizes the original matrix at time minus one half. -/
theorem gram_path (J A B : Matrix ι ι ℂ) (hj : J * J = 1)
    (hab : A * B = 1) (hba : B * A = 1) (hA : Aᴴ * J * A = J) :
    ∃ p : ℝ → Matrix ι ι ℂ, Continuous p ∧ p 0 = 1 ∧
      (∀ s t, p (s + t) = p s * p t) ∧ (∀ t, (p t)ᴴ * J * p t = J) ∧
      (∀ t, (p t).det = 1) ∧ (A * p (-1 / 2))ᴴ * (A * p (-1 / 2)) = 1 := by
  have hpos := positive_preserves J A hA (metric_inverse_order J A B hj hab hA)
  obtain ⟨W, d, hw, hw', hd, he⟩ := positive_spectrum A B hba
  have hdiag := metric_to_basis W _ _ J hpos he hw
  let p := power W d
  have hp : ∀ t, p t * J * p t = J := fun t ↦
    metric_from_basis W _ J (axis_metric d hd _ hdiag t) hw'
  have h0 : p 0 = 1 := by simp only [p, power, axis_zero, mul_one, hw']
  have h1 : p 1 = Aᴴ * A := by rw [he]; simp only [p, power, axis_one d hd]
  have ha : ∀ s t, p (s + t) = p s * p t := power_add hw d
  have hst : ∀ t, (p t)ᴴ = p t := power_star W d
  refine ⟨p, power_continuous W d, h0, ha, ?_, det_one_path J hj p ha hp, ?_⟩
  · intro t
    rw [hst, hp]
  · apply unitary_from_half A _ (hst _)
    · rw [← h1, ← ha, ← ha, show (-1 / 2 : ℝ) + -1 / 2 + 1 = 0 by norm_num, h0]
    · rw [← h1, ← ha, ← ha, add_comm]

end BMSZ.Theory.Paper.JAMS.PolarPath
