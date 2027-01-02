import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedProductMultiply

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- Right translation uses the fixed inverse transformation. -/
theorem levi_product_right (L : Subgroup H) (P : Subgroup H) (q : L × E ≃ₜ P) (w : E → H) (hq : ∀ x : L × E, (q x).val = x.1.val * w x.2) (B : E → E → E) (hw : ∀ a b, w (B a b) = w a * w b) (A : L → E ≃ₗ[ℝ] E) (ha : ∀ t : L, ∀ a, t.val * w a * t.val⁻¹ = w (A t a)) (p : P) (k : L) (a : E) (h : p = q (k,a)) : ∀ x : L × E, q x * p = q (x.1 * k, B ((A k).symm x.2) a) := by
  subst p
  intro x
  rcases x with ⟨t, b⟩
  exact levi_product_multiply L P q w hq B hw A ha t k b a

end BMSZ.Theory.LeviExtension
