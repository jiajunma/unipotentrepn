import CombUnipotent.Analysis.OpenCellCompactCharacterSmallValues
import CombUnipotent.Analysis.OpenCellCompactDirection
import CombUnipotent.Analysis.NativeTwistDirection
import CombUnipotent.Analysis.OpenCellGeometryRapid
import CombUnipotent.Analysis.IntegralFockBaire

/-! # The normalized small scalar and the diagonal twist -/

namespace BMSZ.Theory.LeviExtension
open BMSZ.Analysis BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms BMSZ.Analysis.OpenCell.Induction
open BMSZ.Analysis.QuotientDual BMSZ.Analysis.Symplectic
open MeasureTheory
open scoped Classical NNReal

theorem chart_target_one {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [LocallyCompactSpace S] [T2Space S] (χ : S →* ℂ) :
  targetScalar χ 1 = 1 := by
  simp [targetScalar]

theorem chart_target_compact {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [LocallyCompactSpace S] [T2Space S] (χ : S → ℂ) (s : S)
    (hs : Measure.modularCharacter s = 1) :
  targetScalar χ s = χ s := by
  simp [targetScalar, hs]

theorem chart_target_mul {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [LocallyCompactSpace S] [T2Space S] (χ : S →* ℂ) (x y : S) :
  targetScalar χ (x*y) = targetScalar χ x * targetScalar χ y := by
  simp only [targetScalar, map_mul, NNReal.coe_mul]
  rw [Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]
  ring

theorem chart_twist_types {G : Type} [Group G] [TopologicalSpace G]
    {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (γ : UnitaryCharacter G) (π : G →* (E →L[ℂ] E))
    {K : Type} [Group K] (i : K →* G)
    (h : CountableTypes i π) :
  CountableTypes i (γ.twist π) := by
  obtain ⟨V, hV, hx⟩ := h
  refine ⟨V, hV, fun x hfin ↦ hx x ?_⟩
  change x ∈ StarExact.Decay.finiteSpace i (γ.twist π) at hfin
  rw [γ.twist_finite] at hfin
  exact hfin

theorem chart_diagonal_direction {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℂ)
    (hχ : ∀ g, χ g ^ 2 = 1)
    {d : ℝ → G} (hd : Direction d) (t : ℝ) :
  χ (d t) = 1 := by
  have h := congrArg (fun x ↦ χ (d x)) (show t = t / 2 + t / 2 by ring)
  rw [hd.add, map_mul, ← pow_two] at h
  exact h.trans (hχ _)

end BMSZ.Theory.LeviExtension
