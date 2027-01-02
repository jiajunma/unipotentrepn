import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedProductRead

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- The variable inverse shift is continuous without choosing a continuous family of linear maps. -/
theorem levi_product_continuous (L : Subgroup H) (P : Subgroup H) (q : L × E ≃ₜ P) (B : E → E → E) (A : L → E ≃ₗ[ℝ] E) (hz : ∀ a, B a 0 = a) (p : P) (k : L) (a : E) (hl : ∀ x : L × E, p * q x = q (k * x.1, B ((A x.1).symm a) x.2)) : Continuous (fun t : L => (A t).symm a) := by
  have h : Continuous (fun t : L => (q.symm (p * q (t, 0))).2) :=
    (q.symm.continuous.comp
      (continuous_const.mul
        (q.continuous.comp (continuous_id.prodMk continuous_const)))).snd
  exact h.congr (fun t => levi_product_read L P q B A hz p k a hl t)

end BMSZ.Theory.LeviExtension
