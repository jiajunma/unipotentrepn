import CombUnipotent.Unitary.UFOrbitProjection
import CombUnipotent.Unitary.UFOrbitClosed
import CombUnipotent.Unitary.UFOrbitFixed
import CombUnipotent.Unitary.UFPowerResult
import CombUnipotent.Unitary.UFMeanNorm
import CombUnipotent.Unitary.UFMeanTest
import CombUnipotent.Unitary.UFMeanError
import CombUnipotent.Unitary.UFActionTest
import CombUnipotent.Unitary.UFPeakPower
import CombUnipotent.Unitary.UFPeakBound
import CombUnipotent.Unitary.UFPeakPositive
import CombUnipotent.Unitary.UFMassPower
import CombUnipotent.Unitary.UFReadModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Module
open scoped Classical InnerProductSpace Topology

variable {K E F W I V H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Fintype I] [DecidableEq I]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every identity neighborhood has a positive normalized finite test operator. -/
theorem column_mass_compact [CompleteSpace V] [CompactSpace K] (U : K →* (V ≃ₗᵢ[ℂ] V)) [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (p : OrthonormalBasis I ℂ H) (hD : Function.Injective D) (hc : ∀ i, Continuous (fun k : K => D k (p i))) (O : Set K) (ho : IsOpen O) (hi : 1 ∈ O) : ∃ m : ℕ, 0 < m ∧ ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (T : K → Matrix J J ℂ) (v : J → ℂ) (c : ℝ) (N : V →L[ℝ] V), unitaryMatrixAction T ∧ 0 < c ∧ c ≤ 1 ∧ (∀ w, ∃ y : PiLp 2 (fun _ : J => V), hilbertRead v y = N w ∧ ∀ k, U k (N w) = hilbertRead (T k *ᵥ v) y ∧ U k (N w) ∈ Submodule.span ℂ (Set.range fun i : J => y i)) ∧ (∀ w, ‖N w‖ ≤ ‖w‖) ∧ (∀ w, (∀ k ∈ O, ‖U k w - w‖ ≤ ‖w‖/4) → ‖N w - w‖ ≤ ‖w‖/2) ∧ ∀ w, compactMean (fun k => unitaryPeak D p k ^ m) (fun k => U k w) c (N w) := by
  obtain ⟨a, r, s, m, ha, har, hr, hm, hoff, hcov, he⟩ :=
    unitaryPeak_power_cover D hD p hc O ho hi
  exact ⟨m, hm, column_mass_peak_power U D p hc O a r ha har hoff s hcov m he⟩

end BMSZ.Theory.Paper.JAMS
