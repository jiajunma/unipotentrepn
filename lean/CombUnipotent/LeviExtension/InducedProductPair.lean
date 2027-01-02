import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedProductLeft
import CombUnipotent.LeviExtension.InducedProductRight
import CombUnipotent.LeviExtension.InducedProductContinuous

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- Both translations hold simultaneously in the same lifted chart. -/
theorem levi_product_pair (L : Subgroup H) (P : Subgroup H) (q : L × E ≃ₜ P) (w : E → H) (hq : ∀ x : L × E, (q x).val = x.1.val * w x.2) (B : E → E → E) (hw : ∀ a b, w (B a b) = w a * w b) (A : L → E ≃ₗ[ℝ] E) (ha : ∀ t : L, ∀ a, t.val * w a * t.val⁻¹ = w (A t a)) (hz : ∀ a, B a 0 = a) : ∀ p : P, ∃ (k : L) (a : E), p = q (k,a) ∧ Continuous (fun t : L => (A t).symm a) ∧ (∀ x : L × E, p * q x = q (k * x.1, B ((A x.1).symm a) x.2)) ∧ (∀ x : L × E, q x * p = q (x.1 * k, B ((A k).symm x.2) a)) := by
  intro p
  let k := (q.symm p).1
  let a := (q.symm p).2
  have h : p = q (k, a) := by
    dsimp [k, a]
    exact (q.apply_symm_apply p).symm
  have hl := levi_product_left L P q w hq B hw A ha p k a h
  have hr := levi_product_right L P q w hq B hw A ha p k a h
  refine ⟨k, a, h, ?_, hl, hr⟩
  exact levi_product_continuous L P q B A hz p k a hl

end BMSZ.Theory.LeviExtension
