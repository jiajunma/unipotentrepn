import CombUnipotent.LeviExtension.InducedModRationalize
import CombUnipotent.LeviExtension.InducedModRoot
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The normalizing scalar derivative is half the embedded modulus derivative. -/
theorem section_sqrt_modulus_jet (D : Decomposition Q dk) (p : ℝ → Q) (lam : ℂ) (hδ : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 lam) : sectionJet (fun t => (Real.sqrt (D.δ (p t)) : ℂ)) 1 (lam / 2) := by
  have hden : Tendsto (fun t => (Real.sqrt (D.δ (p t)) : ℂ) + 1)
      (𝓝[≠] (0 : ℝ)) (𝓝 (2 : ℂ)) := by
    convert (section_sqrt_modulus_tendsto D p lam hδ).add_const (1 : ℂ) using 1 <;> norm_num
  have hnum : Tendsto (sectionSlope (fun t => (D.δ (p t) : ℂ)) 1)
      (𝓝[≠] (0 : ℝ)) (𝓝 lam) := hδ
  have hdiv : Tendsto (fun t =>
      sectionSlope (fun t => (D.δ (p t) : ℂ)) 1 t /
        ((Real.sqrt (D.δ (p t)) : ℂ) + 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (lam / 2)) :=
    hnum.div hden (by norm_num)
  change Tendsto (sectionSlope (fun t => (Real.sqrt (D.δ (p t)) : ℂ)) 1)
    (𝓝[≠] (0 : ℝ)) (𝓝 (lam / 2))
  have heq : sectionSlope (fun t => (Real.sqrt (D.δ (p t)) : ℂ)) 1 =
      fun t => sectionSlope (fun t => (D.δ (p t) : ℂ)) 1 t /
        ((Real.sqrt (D.δ (p t)) : ℂ) + 1) := by
    funext t
    exact section_sqrt_modulus_slope D p t
  rw [heq]
  exact hdiv

end BMSZ.Theory.LeviExtension
