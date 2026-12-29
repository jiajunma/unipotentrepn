import CombUnipotent.Annihilator.Adjoint

/-! # Evaluation on a string of length at most three

A truncation bound for one input is sufficient for the formula.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.LieData

open Module

variable (D : LieData)

theorem exponential_quadratic (x a b c z : D.L) (N : ℕ) (hN : 3 ≤ N)
    (ha : ⁅x,a⁆ = b) (hb : ⁅x,b⁆ = (2 : ℂ) • c)
    (hc : ⁅x,c⁆ = 0) (hz : a+b+c = z) :
    D.exponential (x,N) a = z := by
  let T : Module.End ℂ D.L := LieAlgebra.ad ℂ D.L x
  have h0 : (T ^ 0) a = a := by rw [pow_zero]; rfl
  have h1 : (T ^ 1) a = b := by rw [pow_one]; exact ha
  have h2 : (T ^ 2) a = (2 : ℂ) • c := by
    rw [pow_succ' T 1]
    change T ((T ^ 1) a) = _
    rw [h1]
    exact hb
  have h3 : (T ^ 3) a = 0 := by
    rw [pow_succ' T 2]
    change T ((T ^ 2) a) = _
    rw [h2, map_smul, show T c = 0 from hc, smul_zero]
  -- Only the orbit of a needs to vanish after the third application.
  have htail (i : ℕ) (hi : 3 ≤ i) : (T ^ i) a = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 3 k, pow_add]
    change (T ^ k) ((T ^ 3) a) = 0
    rw [h3, map_zero]
  let f : ℕ → D.L := fun i => (i.factorial : ℂ)⁻¹ • (T ^ i) a
  simp only [exponential, LinearMap.sum_apply, LinearMap.smul_apply]
  change ∑ i ∈ Finset.range N, f i = z
  have hsum : ∑ i ∈ Finset.range 3, f i = ∑ i ∈ Finset.range N, f i := by
    apply Finset.sum_subset (Finset.range_mono hN)
    intro i _ hi
    have hi' : 3 ≤ i := le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    simp only [f, htail i hi', smul_zero]
  -- The factorial in the quadratic term cancels the coefficient of c.
  rw [← hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, h0, h1, h2,
    smul_smul]
  norm_num [Nat.factorial] <;> exact hz

end BMSZ.Counting.Continuation.AV.LieData
