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
import CombUnipotent.Unitary.UFMassPeak
import CombUnipotent.Unitary.UFMassResult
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

/-- An inverse peak coefficient supplies the normalized finite operator. -/
theorem column_mass_peak_power [CompleteSpace V] (U : K →* (V ≃ₗᵢ[ℂ] V)) [Nonempty I] (D : K →* (H ≃ₗᵢ[ℂ] H)) (p : OrthonormalBasis I ℂ H) (hc : ∀ i, Continuous (fun k : K => D k (p i))) (O : Set K) (a r : ℝ) (ha : 0 ≤ a) (har : a < r) (hoff : ∀ k, k ∉ O → unitaryPeak D p k ≤ a) (s : Finset K) (hcov : ∀ k : K, ∃ h ∈ s, r < unitaryPeak D p (h⁻¹*k)) (m : ℕ) (he : 8 * (s.card : ℝ) * a^m ≤ r^m)  : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (T : K → Matrix J J ℂ) (v : J → ℂ) (c : ℝ) (N : V →L[ℝ] V), unitaryMatrixAction T ∧ 0 < c ∧ c ≤ 1 ∧ (∀ w, ∃ y : PiLp 2 (fun _ : J => V), hilbertRead v y = N w ∧ ∀ k, U k (N w) = hilbertRead (T k *ᵥ v) y ∧ U k (N w) ∈ Submodule.span ℂ (Set.range fun i : J => y i)) ∧ (∀ w, ‖N w‖ ≤ ‖w‖) ∧ (∀ w, (∀ k ∈ O, ‖U k w - w‖ ≤ ‖w‖/4) → ‖N w - w‖ ≤ ‖w‖/2) ∧ ∀ w, compactMean (fun k => unitaryPeak D p k ^ m) (fun k => U k w) c (N w) := by
  obtain ⟨J, hJ, hδ, T, a₀, v, hT, hb⟩ :=
    unitaryPeak_inverse_test D p hc m
  letI : Fintype J := hJ
  letI : DecidableEq J := hδ
  obtain ⟨h₀, hu⟩ := column_mass_peak_bounds D p
  obtain ⟨c, N, h⟩ :=
    column_mass_estimates T U hT a₀ v (unitaryPeak D p) h₀ hu O a r ha har
      hoff s hcov m he hb
  exact ⟨J, hJ, hδ, T, v, c, N, hT, h.1.1, h.1.2.1, h.2.1, h.2.2.1,
    h.2.2.2.1, h.2.2.2.2⟩

end BMSZ.Theory.Paper.JAMS
