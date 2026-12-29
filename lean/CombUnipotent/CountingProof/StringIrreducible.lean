import CombUnipotent.CountingProof.StringOperators
import CombUnipotent.CountingProof.StringSubmodules

/-! # Irreducibility of each nonempty Jordan string

The last nonzero vector under repeated raising spans the first
coordinate. Each successive lowering coefficient is nonzero
until the last coordinate has been reached.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open LinearMap BMSZ.Orbit

theorem row_simple (n : ℕ) (U : Submodule ℂ (Fin (n+1) → ℂ))
    (hz : U ≠ ⊥)
    (he : ∀ x ∈ U, (rowTriple (n+1)).E x ∈ U)
    (hf : ∀ x ∈ U, (rowTriple (n+1)).F x ∈ U) : U = ⊤ := by
  change ∀ x ∈ U, StringSpace.shift n x ∈ U at he
  change ∀ x ∈ U, StringSpace.lowering n x ∈ U at hf
  let E : Module.End ℂ (Fin (n+1) → ℂ) := StringSpace.shift n
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨k, hk⟩ : IsNilpotent E := raising_nilpotent (rowTriple (n+1))
  have hpow (m : ℕ) : (E ^ m) x ∈ U := by
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      rw [pow_succ']
      exact he _ ih
  -- The last nonzero vector in the raising chain lies in the kernel.
  have hker (m : ℕ) (hm : (E ^ m) x = 0) :
      ∃ y ∈ U, y ≠ 0 ∧ E y = 0 := by
    induction m with
    | zero => exact (hx0 (by simpa using hm)).elim
    | succ m ih =>
      by_cases h : (E ^ m) x = 0
      · exact ih h
      · refine ⟨_, hpow m, h, ?_⟩
        rw [pow_succ'] at hm
        exact hm
  obtain ⟨y, hy, hy0, hEy⟩ := hker k (by rw [hk]; rfl)
  change StringSpace.shift n y = 0 at hEy
  have htail (i : Fin n) : y i.succ = 0 := by
    simpa using congrFun hEy i.castSucc
  let e (i : Fin (n+1)) : Fin (n+1) → ℂ := Pi.single i 1
  have hy_eq : y = y 0 • e 0 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [e]
    | succ i => simp [e, htail]
  have hy_head : y 0 ≠ 0 := by
    intro h
    apply hy0
    calc
      y = y 0 • e 0 := hy_eq
      _ = 0 := by rw [h, zero_smul]
  have cancel (c : ℂ) (hc : c ≠ 0) (v : Fin (n+1) → ℂ)
      (hv : c • v ∈ U) : v ∈ U := by
    simpa [smul_smul, hc] using U.smul_mem c⁻¹ hv
  -- Lowering carries each coordinate vector to a nonzero multiple of the next.
  have hall (i : Fin (n+1)) : e i ∈ U := by
    induction i using Fin.induction with
    | zero =>
      apply cancel (y 0) hy_head
      rw [← hy_eq]
      exact hy
    | succ i ih =>
      have hc : StringSpace.factor i ≠ 0 := by
        unfold StringSpace.factor
        apply mul_ne_zero
        · exact_mod_cast Nat.succ_ne_zero i.val
        · apply sub_ne_zero.mpr
          exact_mod_cast (Nat.ne_of_lt i.isLt).symm
      have hl : StringSpace.lowering n (e i.castSucc) =
          StringSpace.factor i • e i.succ := by
        funext j
        cases j using Fin.cases with
        | zero => simp [e]
        | succ j =>
          by_cases h : j = i
          · subst j
            simp [e]
          · simp [e, Pi.single_apply, h, Ne.symm h]
      apply cancel _ hc
      rw [← hl]
      exact hf _ ih
  apply top_unique
  intro v _
  have hv : v = ∑ i : Fin (n+1), v i • e i := by
    funext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  rw [hv]
  exact U.sum_mem fun i _ ↦ U.smul_mem _ (hall i)


theorem simple_row {n : ℕ} (hn : 0 < n) : Simple (rowTriple n) ⊤ := by
  cases n with
  | zero => omega
  | succ n =>
    exact ⟨⟨fun _ _ ↦ Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩, top_ne_bot,
      fun U _ hu hne ↦ row_simple n U hne hu.raise hu.lower⟩

end BMSZ.Counting.Neutral
