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

/-- Left translation uses the variable inverse transformation. -/
theorem levi_product_left (L : Subgroup H) (P : Subgroup H) (q : L × E ≃ₜ P) (w : E → H) (hq : ∀ x : L × E, (q x).val = x.1.val * w x.2) (B : E → E → E) (hw : ∀ a b, w (B a b) = w a * w b) (A : L → E ≃ₗ[ℝ] E) (ha : ∀ t : L, ∀ a, t.val * w a * t.val⁻¹ = w (A t a)) (p : P) (k : L) (a : E) (h : p = q (k,a)) : ∀ x : L × E, p * q x = q (k * x.1, B ((A x.1).symm a) x.2) := by
  subst p
  rintro ⟨t, b⟩
  exact levi_product_multiply L P q w hq B hw A ha k t a b

end BMSZ.Theory.LeviExtension
