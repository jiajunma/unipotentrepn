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
import CombUnipotent.Unitary.UFCommonLinear
import CombUnipotent.Unitary.UFCommonInter

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix Set Filter BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical InnerProductSpace Topology

variable {K G V W I H : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group G] [Fintype I] [DecidableEq I] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- One finite type space contains every evaluation of every fixed column. -/
theorem column_common_space (T : K → Matrix I I ℂ) (U : K →* (V ≃ₗᵢ[ℂ] V)) (hT : unitaryMatrixAction T) (r : K →* Module.End ℂ V) (hρ : ∀ k w, r k w = U k w) (hr : FiniteTypes r) (S : K →* (PiLp 2 (fun _ : I => V) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : I => V))) (hS : ∀ k x, S k x = hilbertColumnAction T U k x)  : ∃ E : Submodule ℂ V, FiniteDimensional ℂ E ∧ ∀ x, (∀ k, S k x = x) → ∀ v, hilbertRead v x ∈ E := by
  obtain ⟨τ, hτ⟩ := matrixColumnAction_hom T hT
  obtain ⟨E, hE, hmem⟩ := hr τ
  refine ⟨E, hE, ?_⟩
  intro x hx v
  obtain ⟨B, hB⟩ := column_common_linear x
  rw [← hB v]
  exact hmem B (column_common_intertwines T U r hρ S hS x hx τ hτ B hB) v

end BMSZ.Theory.Paper.JAMS
