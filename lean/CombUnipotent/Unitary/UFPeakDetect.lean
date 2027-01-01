import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- All the displacements vanish if and only if all the vectors are fixed. -/
theorem unitaryPeak_zero_sum [Fintype ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (k : K) :
    (∑ i : ι, ‖v i - D k (v i)‖ ^ 2) = 0 ↔ ∀ i, D k (v i) = v i := by
  have hnonneg : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ ‖v i - D k (v i)‖ ^ 2 :=
    fun i _ => sq_nonneg _
  constructor
  · intro h i
    have hz : ‖v i - D k (v i)‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    have hsub : v i - D k (v i) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    exact (sub_eq_zero.mp hsub).symm
  · intro h
    apply (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mpr
    intro i _
    simp [h i]

end BMSZ.Theory.Paper.JAMS
