import CombUnipotent.LeviExtension.PencilWittEntry
import CombUnipotent.Orbit.OrthogonalFamily

/-! # A common sum of nilpotency exponents annihilates the pointwise sum map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily
open scoped Classical

variable {ι : Type} {U W V : ι → Type}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- A common sum of nilpotency exponents annihilates the pointwise sum map. -/
theorem pencil_witt_zero [Fintype ι] (N : ∀ i, End ℂ (W i)) (n : ι → ℕ) (h : ∀ i, N i ^ n i = 0) : sumMap N ^ (∑ i, n i) = 0 := by
  apply LinearMap.ext
  intro x
  apply funext
  intro i
  have hle : n i ≤ ∑ j, n j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  have hpow : N i ^ (∑ j, n j) = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, h i, zero_mul]
  rw [pencil_witt_entry, hpow]
  simp

end BMSZ.Theory.LeviExtension.Effective
