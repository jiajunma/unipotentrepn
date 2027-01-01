import CombUnipotent.LeviExtension.InducedImageRange
import CombUnipotent.LeviExtension.InducedImageLinear
import CombUnipotent.LeviExtension.InducedGradeFaithful
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Every upper isometry has a unique pair and the sum is its skew part. -/
theorem radical_upper_unique (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgC : ∀ d x, radicalGrade l d x → radicalGrade l d (C x)) (hgs : ∀ d x, radicalGrade l d x → radicalGrade l d (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hX : ∀ x, x ∈ X ↔ radicalSlice l 1 C s x) (hZ : ∀ z, z ∈ Z ↔ radicalSlice l 2 C s z) (y : Matrix κ κ ℂ) (hy : radicalUpper l C s y)  : ∃! a : X × Z, radicalChart X Z a = y ∧ (2 : ℝ)⁻¹ • (y - s y) = a.1.val + a.2.val := by
  obtain ⟨a, ha⟩ := (radical_upper_range l hl C s hc hs hgC hgs hC hS X Z hX hZ y).mp hy
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · rw [← ha]
    exact radical_upper_linear_reading l C s hs hS a.1.val a.2.val
      ((hX _).mp a.1.property) ((hZ _).mp a.2.property)
  · intro b hb
    apply radical_layer_injective l hl X Z
      (fun x => ((hX _).mp x.property).1)
      (fun u => ((hZ _).mp u.property).1)
    exact hb.1.trans ha.symm

end BMSZ.Theory.LeviExtension
