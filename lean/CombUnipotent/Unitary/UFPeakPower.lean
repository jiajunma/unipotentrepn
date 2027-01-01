import CombUnipotent.Unitary.UFPowerChoice
import CombUnipotent.Unitary.UFPeakEnergy
import CombUnipotent.Unitary.UFPeakPositive
import CombUnipotent.Unitary.UFPeakOne
import CombUnipotent.Unitary.UFPeakStrict
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Powers of the normalized trace peak satisfy the finite cover inequality. -/
theorem unitaryPeak_power_cover [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [Fintype ι] [Nonempty ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (hD : Function.Injective D) (b : OrthonormalBasis ι ℂ V) (hc : ∀ i, Continuous (fun k : K => D k (b i))) (O : Set K) (ho : IsOpen O) (hi : 1 ∈ O) : ∃ a r : ℝ, ∃ s : Finset K, ∃ m : ℕ, 0 ≤ a ∧ a < r ∧ r < 1 ∧ 0 < m ∧ (∀ k, k ∉ O → unitaryPeak D b k ≤ a) ∧ (∀ k : K, ∃ h ∈ s, r < unitaryPeak D b (h⁻¹*k)) ∧ 8 * (s.card : ℝ) * a^m ≤ r^m := by
  refine compact_peak_choice (unitaryPeak D b) ?_ ?_ ?_ ?_ O ho hi
  · have hf : ∀ i ∈ (Finset.univ : Finset ι),
        Continuous (fun k : K => b i + D k (b i)) := by
      intro i _
      exact continuous_const.add (hc i)
    have hsum := continuous_family_energy (X := K) (V := V)
      (Finset.univ : Finset ι) (fun i k => b i + D k (b i)) hf
    have hsum' : Continuous (fun k : K => ∑ i : ι, ‖b i + D k (b i)‖ ^ 2) := by
      simpa using hsum
    exact hsum'.div_const (4 * (Fintype.card ι : ℝ))
  · exact fun k => unitaryPeak_nonneg D b k
  · exact unitaryPeak_one D b (fun i => b.norm_eq_one i)
  · exact fun k hk => unitaryPeak_strict D hD b k hk

end BMSZ.Theory.Paper.JAMS
