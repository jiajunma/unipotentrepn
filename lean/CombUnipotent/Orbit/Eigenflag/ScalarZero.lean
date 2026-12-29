import CombUnipotent.Orbit.Eigenflag.SeriesPoint

/-! # Restriction of formal series to the scalar hyperplane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPowerSeries

variable {K σ : Type*} [Field K]

/-- Keep precisely the coefficients with zero exponent at the chosen index. -/
def scalar_part (j : σ) (f : MvPowerSeries σ K) : MvPowerSeries σ K :=
  fun m ↦ if m j = 0 then coeff m f else 0

/-- Restriction to the coordinate hyperplane, viewed as an endomorphism. -/
def scalar_zero (j : σ) : MvPowerSeries σ K →ₐ[K] MvPowerSeries σ K where
  toFun := scalar_part j
  map_zero' := by
    refine MvPowerSeries.ext fun m ↦ ?_
    change (if m j = 0 then coeff m (0 : MvPowerSeries σ K) else 0) = _
    simp
  map_one' := by
    classical
    refine MvPowerSeries.ext fun m ↦ ?_
    change (if m j = 0 then coeff m (1 : MvPowerSeries σ K) else 0) = _
    by_cases hm : m = 0 <;> simp [coeff_one,hm]
  map_add' f g := by
    refine MvPowerSeries.ext fun m ↦ ?_
    rw [_root_.map_add]
    change (if m j = 0 then coeff m (f + g) else 0) =
      (if m j = 0 then coeff m f else 0) + (if m j = 0 then coeff m g else 0)
    split <;> simp
  map_mul' f g := by
    classical
    refine MvPowerSeries.ext fun m ↦ ?_
    rw [coeff_mul]
    change (if m j = 0 then coeff m (f * g) else 0) =
      ∑ p ∈ Finset.antidiagonal m, (if p.1 j = 0 then coeff p.1 f else 0) *
        (if p.2 j = 0 then coeff p.2 g else 0)
    rw [coeff_mul]
    by_cases hm : m j = 0
    · rw [ite_eq_left hm]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h := congrArg (fun d : σ →₀ ℕ ↦ d j) (Finset.mem_antidiagonal.mp hp)
      change p.1 j + p.2 j = m j at h
      rw [ite_eq_left (show p.1 j = 0 by omega),ite_eq_left (show p.2 j = 0 by omega)]
    · rw [ite_eq_right hm]
      symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have h := congrArg (fun d : σ →₀ ℕ ↦ d j) (Finset.mem_antidiagonal.mp hp)
      change p.1 j + p.2 j = m j at h
      by_cases ha : p.1 j = 0
      · rw [ite_eq_right (show p.2 j ≠ 0 by omega),mul_zero]
      · rw [ite_eq_right ha,zero_mul]
  commutes' a := by
    classical
    refine MvPowerSeries.ext fun m ↦ ?_
    change (if m j = 0 then coeff m (C a : MvPowerSeries σ K) else 0) = coeff m (C a)
    by_cases hm : m = 0 <;> simp [coeff_C,hm]

theorem coeff_scalar_zero (j : σ) (x : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    coeff m (scalar_zero j x) = if m j = 0 then coeff m x else 0 := rfl

theorem scalar_zero_iff (j : σ) (x : MvPowerSeries σ K) :
    scalar_zero j x = 0 ↔ X j ∣ x := by
  rw [X_dvd_iff]
  constructor
  · intro h m hm
    have e := congrArg (coeff m) h
    simpa [coeff_scalar_zero,hm] using e
  · intro h
    refine MvPowerSeries.ext fun m ↦ ?_
    rw [coeff_scalar_zero,_root_.map_zero]
    split
    · exact h _ ‹_›
    · rfl

theorem ker_scalar_zero (j : σ) :
    RingHom.ker (scalar_zero (K := K) j).toRingHom = Ideal.span {X j} := by
  ext f
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  exact scalar_zero_iff j f

theorem scalar_prime (j : σ) :
    (Ideal.span {X j} : Ideal (MvPowerSeries σ K)).IsPrime := by
  rw [← ker_scalar_zero]
  exact RingHom.ker_isPrime _

theorem scalar_zero_sub (j : σ) (x y : MvPowerSeries σ K) :
    scalar_zero j x = scalar_zero j y ↔ X j ∣ (x - y) := by
  rw [← scalar_zero_iff, _root_.map_sub, sub_eq_zero]

end BMSZ.Orbit.Eigenflag
