import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFReadOrbit
import CombUnipotent.Unitary.UFReadAction
import CombUnipotent.Unitary.UFColumnHom
import CombUnipotent.Unitary.UFPeakPower
import CombUnipotent.Unitary.UFActionTest
import CombUnipotent.Unitary.UFHeightInvariant
import CombUnipotent.Unitary.UFMeanReal
import CombUnipotent.Unitary.UFAppliedAlternative
import CombUnipotent.Unitary.UFAppliedRadius
import CombUnipotent.Unitary.UFTestScalar
import CombUnipotent.Unitary.UFTestTriangle

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Each fixed column defines an intertwiner for the entire matrix action. -/
theorem column_common_intertwines (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U k w) (S : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hS : ∀ k x, S k x = hilbertColumnAction T U k x) (x : PiLp 2 (fun _ : I => V)) (hx : ∀ k, S k x = x) (τ : K →* Module.End ℂ (I → ℂ)) (hτ : ∀ k, τ k = matrixColumnAction T k) (B : (I → ℂ) →ₗ[ℂ] V) (hB : ∀ v, B v = hilbertRead v x) : ∀ k v, B (τ k v) = r k (B v) := by
  intro k v
  rw [hB (τ k v), hB v, hρ k, hτ k]
  exact (hilbertRead_fixed_orbit T U S hS x hx k v).symm

end BMSZ.Theory.Paper.JAMS
