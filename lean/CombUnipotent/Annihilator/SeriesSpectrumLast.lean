import CombUnipotent.Annihilator.SeriesSpectrumData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- A last length of disagreement exists for different allocations. -/
theorem spectrum_last (m l : Fin n → ℕ) (hne : m ≠ l) :
    ∃ r : Fin n, m r ≠ l r ∧ ∀ k : Fin n, r < k → m k = l k := by
  classical
  have hex : ∃ i : Fin n, m i ≠ l i := by
    by_contra h
    apply hne
    funext i
    by_contra hi
    exact h ⟨i, hi⟩
  let s : Finset (Fin n) := Finset.univ.filter (fun i => m i ≠ l i)
  have hs : s.Nonempty := by
    rcases hex with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simp [s, hi]
  refine ⟨s.max' hs, ?_, ?_⟩
  · have hmem : s.max' hs ∈ s := s.max'_mem hs
    have hmem' : s.max' hs ∈ (Finset.univ : Finset (Fin n)).filter
        (fun i => m i ≠ l i) := hmem
    exact (Finset.mem_filter.mp hmem').2
  · intro k hk
    by_contra hmk
    have hkmem : k ∈ s := by
      change k ∈ (Finset.univ : Finset (Fin n)).filter (fun i => m i ≠ l i)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmk⟩
    have hle : k ≤ s.max' hs := s.le_max' k hkmem
    exact (not_le_of_gt hk) hle

end BMSZ.Counting.Continuation.AV.Packet
