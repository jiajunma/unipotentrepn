import CombUnipotent.Annihilator.Dominance

/-! # Integrality of the averaged pairing on an intermediate lattice

Both translated weights remain in the given lattice, so their coroot
evaluations are integers before summing.
-/

namespace BMSZ.Counting.Continuation.AV.Flag.Roots.Lattice

open Module
open scoped Classical

-- Integer-valued real summands give an integer-valued finite sum.
private theorem sum_integer {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = (z : ℝ)) :
    ∃ z : ℤ, (∑ i ∈ s, f i) = (z : ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨v, hv⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨u + v, by rw [Finset.sum_insert ha, hu, hv, Int.cast_add]⟩

variable {D : LieData} {B : Flag D} {R : B.Roots} (Q : R.Lattice) [Fintype R.weyl]

theorem pairing_integer (x q : Q.Q) : ∃ z : ℤ, R.pairing x.val q.val = (z : ℝ) := by
  unfold pairing
  apply sum_integer
  intro w _
  apply sum_integer
  intro α hα
  -- Weyl stability keeps both weights in the intermediate lattice.
  obtain ⟨u, hu⟩ := Q.integral (Q.stable w x.val x.prop) α hα
  obtain ⟨v, hv⟩ := Q.integral (Q.stable w q.val q.prop) α hα
  exact ⟨u * v, by simp [hu, hv]⟩

theorem pairing_nat (x q : Q.Q) (h : 0 ≤ R.pairing x.val q.val) :
    ∃ n : ℕ, R.pairing x.val q.val = (n : ℝ) := by
  obtain ⟨z, hz⟩ := Q.pairing_integer x q
  rw [hz] at h
  have hZ : 0 ≤ z := by exact_mod_cast h
  refine ⟨z.toNat, hz.trans ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hZ]

end BMSZ.Counting.Continuation.AV.Flag.Roots.Lattice
