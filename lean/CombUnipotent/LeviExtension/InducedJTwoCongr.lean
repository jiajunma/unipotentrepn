import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- A local factorization suffices for the derivative. -/
theorem sectionJet_congr (f : ℝ → V) (v u : V) (h : sectionJet f v u) (g : ℝ → V) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t = g t) : sectionJet g v u := by
  unfold sectionJet at h ⊢
  refine Filter.Tendsto.congr' ?_ h
  filter_upwards [he] with t ht
  simp only [sectionSlope, ht]

end BMSZ.Theory.LeviExtension
