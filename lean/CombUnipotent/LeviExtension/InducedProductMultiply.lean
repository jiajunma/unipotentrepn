import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import CombUnipotent.LeviExtension.InducedProductAmbient

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E]
  [AddCommGroup E] [Module ℝ E]

/-- Multiplication in the product chart acts on the first radical coordinate by the second inverse. -/
theorem levi_product_multiply (L : Subgroup H) (P : Subgroup H) (q : L × E ≃ₜ P) (w : E → H) (hq : ∀ x : L × E, (q x).val = x.1.val * w x.2) (B : E → E → E) (hw : ∀ a b, w (B a b) = w a * w b) (A : L → E ≃ₗ[ℝ] E) (ha : ∀ t : L, ∀ a, t.val * w a * t.val⁻¹ = w (A t a)) (k : L) (t : L) (a : E) (b : E) : q (k,a) * q (t,b) = q (k * t, B ((A t).symm a) b) := by
  apply Subtype.ext
  change (q (k, a)).val * (q (t, b)).val = (q (k * t, B ((A t).symm a) b)).val
  rw [hq, hq, hq]
  exact levi_product_ambient L w B hw A ha k t a b

end BMSZ.Theory.LeviExtension
