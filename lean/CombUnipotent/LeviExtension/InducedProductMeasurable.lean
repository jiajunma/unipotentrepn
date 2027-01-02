import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedProductLeft
import CombUnipotent.LeviExtension.InducedProductContinuous

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- Each left translate has the measurable shift needed for the Haar chart. -/
theorem levi_product_measurable (L : Subgroup H) (P : Subgroup H) (q : L × E ≃ₜ P) (w : E → H) (hq : ∀ x : L × E, (q x).val = x.1.val * w x.2) (B : E → E → E) (hw : ∀ a b, w (B a b) = w a * w b) (A : L → E ≃ₗ[ℝ] E) (ha : ∀ t : L, ∀ a, t.val * w a * t.val⁻¹ = w (A t a)) (hz : ∀ a, B a 0 = a) [MeasurableSpace L] [BorelSpace L] [MeasurableSpace E] [BorelSpace E] (p : P) : ∃ (k : L) (d : L → E), Measurable d ∧ ∀ x : L × E, p * q x = q (k * x.1, B (d x.1) x.2) := by
  let k : L := (q.symm p).1
  let a : E := (q.symm p).2
  have hpk : p = q (k, a) := by
    exact (q.apply_symm_apply p).symm
  have hl : ∀ x : L × E, p * q x = q (k * x.1, B ((A x.1).symm a) x.2) :=
    levi_product_left L P q w hq B hw A ha p k a hpk
  refine ⟨k, fun t => (A t).symm a, ?_, ?_⟩
  · exact (levi_product_continuous L P q B A hz p k a hl).measurable
  · exact hl

end BMSZ.Theory.LeviExtension
