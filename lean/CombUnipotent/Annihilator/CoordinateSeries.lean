import CombUnipotent.Annihilator.WeightMoment
import CombUnipotent.Annihilator.Powers

/-! # The polynomial of a closed set in the dual Borel slice -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- Restrict an actual monomial function to X. Each coordinate has
weight the negative of the corresponding positive root. -/
def monomialOn (X : Set (Dual ℂ D.L)) (m : R.Exponents) : X → ℂ :=
  fun ξ ↦ ∏ a : R.positive, (ξ.val (R.negative a))^(m a)

def coordinatesAt (X : Set (Dual ℂ D.L)) (μ : B.Weight) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ (Set.range fun m : {m // R.total m = -μ} ↦ R.monomialOn X m.val)

theorem finite_coordinates (d : R.PositiveDirection) (X : Set (Dual ℂ D.L)) (μ : B.Weight) :
    FiniteDimensional ℂ (R.coordinatesAt X μ) := by
  have := R.finite_exponents d (-μ)
  exact Module.Finite.span_of_finite ℂ (Set.finite_range _)

/-- Weight dimensions of the coordinate ring in the negative coordinates. -/
def coordinateSeries (X : Set (Dual ℂ D.L)) (μ : B.Weight) : ℂ :=
  finrank ℂ (R.coordinatesAt X μ)

/-- Use the same scaling as (3.10). The codimension is relative to the
negative root coordinates, even if the ambient Lie algebra has centre. -/
def cycle (X : Set (Dual ℂ D.L)) : B.h → ℂ :=
  B.moment (R.denominator (R.coordinateSeries X)) (R.positive.card - DualSpace.dim X)

theorem moment_mem (f : B.Weight → ℂ) (j : ℕ) :
    B.moment f j ∈ Powers.space ⊤ j := by
  let g := fun μ : B.Weight ↦ f μ • (⇑μ : B.h → ℂ)^j
  change ∑ᶠ μ, g μ ∈ Powers.space ⊤ j
  by_cases hs : (Function.support g).Finite
  · rw [finsum_eq_sum_of_support_subset g (s := hs.toFinset) (by simp)]
    exact Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ (f μ)
      (Powers.pure (μ := μ) Submodule.mem_top _)
  rw [finsum_of_infinite_support hs]
  exact Submodule.zero_mem _

theorem cycle_mem (X : Set (Dual ℂ D.L)) :
    R.cycle X ∈ Powers.space ⊤ (R.positive.card - DualSpace.dim X) := moment_mem _ _

end Flag.Roots
end BMSZ.Counting.Continuation.AV
