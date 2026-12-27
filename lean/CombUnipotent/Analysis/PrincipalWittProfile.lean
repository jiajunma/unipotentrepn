import CombUnipotent.Analysis.PrincipalWittBalance

/-!
# A rank-one Harish-Chandra estimate from the compact Jacobian
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real MeasureTheory

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (dk : Measure K) [IsProbabilityMeasure dk]
    (f : ℝ → K → ℝ) (hc : ∀ r, Continuous (f r)) (P : ∀ k, Profile (fun r ↦ f r k))
    {ν : ℝ} (hν : 0 ≤ ν)
    (hj : ∀ s, (∫ k, exp (2*ν*f s k) ∂dk) = 1)

include hc in
theorem int_exp (u r : ℝ) : Integrable (fun k ↦ exp (u*f r k)) dk :=
  (Real.continuous_exp.comp (continuous_const.mul (hc r))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hc P hν hj in
theorem upper_bound (r : ℝ) :
    (∫ k, exp (ν*f r k) ∂dk) ≤ exp (4*ν) * (1 + |r|) * exp (-(ν*|r|)) := by
  let s := Finset.range (⌊|r|⌋₊+1)
  have hi (n : ℕ) (_ : n ∈ s) : Integrable (fun k ↦ exp (2*ν*f (step r n) k)) dk :=
    int_exp dk f hc _ _
  have h : (∫ k, exp (ν*f r k) ∂dk) ≤
      ∫ k, exp (4*ν) * exp (-(ν*|r|)) * ∑ n ∈ s, exp (2*ν*f (step r n) k) ∂dk :=
    integral_mono (int_exp dk f hc _ _) ((integrable_finsetSum _ hi).const_mul _)
      (fun k ↦ (P k).pointwise hν r)
  apply h.trans
  rw [integral_const_mul,integral_finsetSum _ hi]
  simp only [hj,Finset.sum_const,nsmul_eq_mul,mul_one,s,Finset.card_range,
    Nat.cast_add,Nat.cast_one]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le (abs_nonneg r)]) (exp_pos _).le)
    (exp_pos _).le

include hc P hν in
theorem lower (r : ℝ) :
    exp (-(ν*|r|)) ≤ ∫ k, exp (ν*f r k) ∂dk := by
  have h := integral_mono (integrable_const (μ := dk) (exp (-(ν*|r|))))
    (int_exp dk f hc ν r) (fun k ↦ exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_left ((P k).range r).1 hν
      simpa only [mul_neg] using h))
  simpa using h

include hc P hν hj in
def profileHC (b : ℝ) :
    HC (2/2) b ν (fun t : Coord 1 ↦ ∫ k, exp (ν*f (t 0) k) ∂dk) where
  pos t := (exp_pos _).trans_le (lower dk f hc P hν _)
  C := exp (4*ν)
  hC := exp_pos _
  k := 1
  upper t := by
    have h : rho (2/2) b ν t = ν * |t 0| := by
      rw [rho,RankOne.mass_one,RankOne.moment_one]; ring
    rw [h,poly,RankOne.mass_one,pow_one]
    exact upper_bound dk f hc P hν hj _
  lower t := by
    have h : rho (2/2) b ν t = ν * |t 0| := by
      rw [rho,RankOne.mass_one,RankOne.moment_one]; ring
    rw [h]
    have hl := lower dk f hc P hν (t 0)
    exact hl.trans (le_mul_of_one_le_left ((exp_pos _).le.trans hl)
      (one_le_exp_iff.mpr (by positivity)))

end BMSZ.Analysis.Principal.Model.Witt
