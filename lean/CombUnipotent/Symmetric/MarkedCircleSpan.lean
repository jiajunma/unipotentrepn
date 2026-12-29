import CombUnipotent.Symmetric.MarkedCircleDirections

/-! # Recovering the compact Cartan subspace of the imaginary root test -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Complex

variable {n : ℕ} {x : Marked n} {u : Bool} {z : Fin n → ℂ}

def imaginaryPartOf (r : ℂ → ℝ) (z : Fin n → ℂ) (i : Fin n) : ℂ :=
  (r (z i) : ℂ) * I

theorem imaginaryPartOf_mem (hz : z ∈ x.compactPart u) (r : ℂ → ℝ)
    (hr : ∀ c, r (-c) = -r c) : imaginaryPartOf r z ∈ x.circleDirections u := by
  rw [circleDirections_iff, mem_compactPart]
  refine ⟨?_, fun i ↦ by simp [imaginaryPartOf]⟩
  intro i
  rw [mem_compactPart] at hz
  unfold imaginaryPartOf
  rw [hz]
  cases u <;> simp [hr]

theorem split_compact (z : Fin n → ℂ) :
    imaginaryPartOf im z + (-I) • imaginaryPartOf re z = z := by
  funext i
  apply Complex.ext <;> simp [imaginaryPartOf]

theorem span_compact (x : Marked n) (u : Bool) :
    Submodule.span ℂ (x.circleDirections u) = x.compactPart u := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun z hz ↦ ((circleDirections_iff z).mp hz).1
  · intro z hz
    rw [← split_compact z]
    exact Submodule.add_mem _ (Submodule.subset_span (imaginaryPartOf_mem hz im neg_im))
      (Submodule.smul_mem _ _ (Submodule.subset_span (imaginaryPartOf_mem hz re neg_re)))

theorem span_compact_cover (x : Marked n) :
    Submodule.span ℂ x.liftDirections = x.compactPart true := x.span_compact true

theorem imaginary_iff_compact (x : Marked n) (u : Bool) (i j : Fin n) :
    x.imaginary u i j ↔ i ≠ j ∧ coroot i j ∈ Submodule.span ℂ (x.circleDirections u) := by
  rw [span_compact]
  rfl

end BMSZ.Counting.Symmetric.Marked
