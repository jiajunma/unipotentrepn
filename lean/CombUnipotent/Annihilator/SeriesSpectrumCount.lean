import CombUnipotent.Annihilator.SeriesSpectrumData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- A selected monomial has a positive integral multiplicity. -/
theorem spectrum_count (A : Finset ι) (u : Finset κ) (F : κ → Finset ι) (q : κ → ℕ) (hp : ∃ k ∈ u, A = F k ∧ 0 < q k) : 0 < (∑ k ∈ u, if A = F k then q k else 0) := by
  apply Finset.sum_pos'
  · intro k hk
    exact Nat.zero_le _
  · rcases hp with ⟨k, hk, hA, hq⟩
    refine ⟨k, hk, ?_⟩
    rw [if_pos hA]
    exact hq

end BMSZ.Counting.Continuation.AV.Packet
