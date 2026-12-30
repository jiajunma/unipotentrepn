import CombUnipotent.AC.HomPoints

/-! # Entries and grading of the two rectangular maps -/

namespace BMSZ.AC.TypeA.HomSymbol
open BMSZ
open BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol
open BMSZ.Howe.JointTest
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial Module
open scoped Classical
set_option maxHeartbeats 650000

/-- The matrix to the target retains the unequal signs. -/
theorem pointA_entry {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (i : Fin N) (a : Fin n) :
  pointA s t z i a = if sameSign s t (i,a) then 0 else z (i,a) := by
  change (((if sameSign s t (i, a) then 0 else LinearMap.proj (i, a)) :
    (Sites N n → ℂ) →ₗ[ℂ] ℂ) z) = _
  split <;> rfl

/-- The matrix to the source retains the equal signs. -/
theorem pointB_entry {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (a : Fin n) (i : Fin N) :
  pointB s t z a i = if sameSign s t (i,a) then z (i,a) else 0 := by
  classical
  by_cases h : sameSign s t (i, a) <;> simp [pointB, h]

/-- Together the two maps recover the original point. -/
theorem split_entry {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (i : Fin N) (a : Fin n) :
  pointA s t z i a + pointB s t z a i = z (i,a) := by
  change ((if sameSign s t (i, a) then (0 : (Sites N n → ℂ) →ₗ[ℂ] ℂ) else LinearMap.proj (i, a)) z) +
      ((if sameSign s t (i, a) then LinearMap.proj (i, a) else (0 : (Sites N n → ℂ) →ₗ[ℂ] ℂ)) z) = z (i, a)
  by_cases h : s i = t a
  · simp [sameSign, h]
  · simp [sameSign, h]

/-- The target product reverses signs. -/
theorem target_off {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (i j : Fin N) (h : s i = s j) :
  (pointA s t z * pointB s t z) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hja : s j = t a
  · have hia : s i = t a := h.trans hja
    have hp : sameSign s t (i, a) = true := by simp [sameSign, hia]
    have hA : (pointA s t z) i a = 0 := by
      change ((if sameSign s t (i, a) then 0 else LinearMap.proj (i, a)) :
        (Sites N n → ℂ) →ₗ[ℂ] ℂ) z = 0
      rw [if_pos hp, LinearMap.zero_apply]
    rw [hA, zero_mul]
  · have hn : ¬ (sameSign s t (j, a) = true) := by simp [sameSign, hja]
    have hB : (pointB s t z) a j = 0 := by
      change ((if sameSign s t (j, a) then LinearMap.proj (j, a) else 0) :
        (Sites N n → ℂ) →ₗ[ℂ] ℂ) z = 0
      rw [if_neg hn, LinearMap.zero_apply]
    rw [hB, mul_zero]

/-- The source product reverses signs. -/
theorem source_off {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool) (z : Sites N n → ℂ) (a c : Fin n) (h : t a = t c) :
  (pointB s t z * pointA s t z) a c = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hsi : s i = t a
  · have hsc : s i = t c := hsi.trans h
    have hA : pointA s t z i c = 0 := by
      simp [pointA, Matrix.ofLinearEquiv, LinearMap.pi, LinearMap.proj, sameSign, hsc]
    rw [hA, mul_zero]
  · have hB : pointB s t z a i = 0 := by
      simp [pointB, Matrix.ofLinearEquiv, LinearMap.pi, LinearMap.proj, sameSign, hsi]
    rw [hB, zero_mul]

end BMSZ.AC.TypeA.HomSymbol
