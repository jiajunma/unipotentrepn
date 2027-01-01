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
import CombUnipotent.Unitary.UFCommonSpace

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Evaluations of one family of fixed witnesses give a common finite output space. -/
theorem column_common_range
    (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (hT : unitaryMatrixAction T)
    (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U k w) (hr : FiniteTypes r)
    (S : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V)))
    (hS : ∀ k x, S k x = hilbertColumnAction T U k x) (v : I → ℂ)
    (N : V →L[ℝ] V) (hN : ∀ w, ∃ y, (∀ k, S k y = y) ∧ hilbertRead v y = N w) :
    ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ w, N w ∈ E := by
  obtain ⟨E, hE, hmem⟩ := column_common_space T U hT r hρ hr S hS
  refine ⟨E, hE, ?_⟩
  intro w
  obtain ⟨y, hy, he⟩ := hN w
  rw [← he]
  exact hmem y hy v

end BMSZ.Theory.Paper.JAMS
