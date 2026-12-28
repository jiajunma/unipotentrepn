import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # Finite sampling in the convex hull of a compact image -/

noncomputable section
namespace BMSZ.Theory.MixedIntegral.Quadrature
open Set MeasureTheory
open scoped Classical

def weights (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

theorem compact_weights (n : ℕ) : IsCompact (weights n) := by
  have h₀ : IsClosed (Ici (0 : Fin n → ℝ)) := isClosed_Ici
  have h₁ : IsClosed {x : Fin n → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h : IsClosed (weights n) := h₀.inter h₁
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset h ?_
  intro x hx
  refine ⟨hx.1,fun i ↦ ?_⟩
  change x i ≤ (1 : ℝ)
  exact (Finset.single_le_sum (f := x) (fun j _ ↦ hx.1 j)
    (Finset.mem_univ i)).trans_eq hx.2

variable {K E : Type} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : K → E)

def sums (n : ℕ) : Set E :=
  (fun p : (Fin n → ℝ) × (Fin n → K) ↦ ∑ i, p.1 i • f (p.2 i)) ''
    (weights n ×ˢ Set.univ)

omit [TopologicalSpace K] in
theorem sums_in (n : ℕ) : sums f n ⊆ convexHull ℝ (range f) := by
  rintro _ ⟨⟨w,x⟩,⟨hw,_⟩,rfl⟩
  exact mem_convexHull_of_exists_fintype w (f ∘ x) hw.1 hw.2
    (fun _ ↦ Set.mem_range_self _) rfl

theorem compact_sums [CompactSpace K] (hf : Continuous f) (n : ℕ) :
    IsCompact (sums f n) :=
  ((compact_weights n).prod isCompact_univ).image (by fun_prop)

end BMSZ.Theory.MixedIntegral.Quadrature
