import CombUnipotent.Howe.TraceCoadjoint
import CombUnipotent.Analysis.ThetaCompactTypes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Data.Fintype.Option

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter BMSZ.Howe.Scale BMSZ.Analysis BMSZ.Analysis.Polar.Lie
open BMSZ.Analysis.RootDensity ClassicalSpace BMSZ.Analysis.SectionTen.InductionStep
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι κ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] [DecidableEq κ]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

open Set BMSZ.Analysis.SectionTen.HarishChandra
variable {G K₀ E I : Type} [Group G] [Group K₀] [TopologicalSpace K₀]
  [IsTopologicalGroup K₀] [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

/-- A height equal to one on the compact group is invariant on the right. -/
theorem frequency_path_height (H : G → ℝ) (hm : ∀ g h, H (g*h) ≤ H g * H h) (ιK : K₀ →* G) (hk : ∀ k, H (ιK k) = 1) : ∀ g k, H (g * ιK k) = H g := by
  intro g k
  apply le_antisymm
  · have h := hm g (ιK k)
    rw [hk, mul_one] at h
    exact h
  · have h := hm (g * ιK k) (ιK k⁻¹)
    rw [hk] at h
    rw [map_inv, mul_inv_cancel_right, mul_one] at h
    exact h

end BMSZ.Theory.Paper.JAMS
