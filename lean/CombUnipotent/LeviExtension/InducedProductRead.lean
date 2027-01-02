import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- The second coordinate of the translate at zero is the varying shift. -/
theorem levi_product_read (L : Subgroup H) (P : Subgroup H) (q : L × E ≃ₜ P) (B : E → E → E) (A : L → E ≃ₗ[ℝ] E) (hz : ∀ a, B a 0 = a) (p : P) (k : L) (a : E) (hl : ∀ x : L × E, p * q x = q (k * x.1, B ((A x.1).symm a) x.2)) (t : L) : (q.symm (p * q (t,0))).2 = (A t).symm a := by
  rw [hl (t, 0), q.symm_apply_apply]
  exact hz ((A t).symm a)

end BMSZ.Theory.LeviExtension
