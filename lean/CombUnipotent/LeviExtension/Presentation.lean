import CombUnipotent.Theory.GoodIntegralOscillatorCWTrace
import CombUnipotent.Theory.WavefrontColumnRule
import CombUnipotent.Analysis.OpenCellFrechetConvolution

/-! # Finite presentations and the intrinsic trace on the image -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.OpenCell Analysis.OpenCell.Frechet
open WavefrontRow.Incidence.Germs WavefrontRow.Incidence.Germs.Column
open GoodIntegral.OscillatorChoice.Rallis.CW.Images
open MeasureTheory Filter Topology
open scoped Classical

variable {E I J : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [Fintype I] [Fintype J]
  (v : I → E) (d : I → E →L[ℂ] ℂ)

/-- The operator given by a finite list of vectors and continuous
functionals. No linear independence is required. -/
def presentation : E →L[ℂ] E :=
  ∑ i, (d i).smulRight (v i)

theorem presentation_apply (x : E) :
    presentation v d x = ∑ i, d i x • v i := by
  simp [presentation]

theorem presentation_range :
    (presentation v d).range ≤ Submodule.span ℂ (Set.range v) := by
  rintro _ ⟨x,rfl⟩
  change presentation v d x ∈ _
  rw [presentation_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

theorem presentation_finite : FiniteDimensional ℂ (presentation v d).range := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  exact Submodule.finiteDimensional_of_le (presentation_range v d)

/-- Compute the trace on the actual image by enlarging the image
to the span of the vectors in the presentation. -/
theorem presentation_trace :
    FiniteTrace.tr (presentation v d).toLinearMap = ∑ i, d i (v i) := by
  let M := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let x (i : I) : M := ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let a (i : I) := (d i).toLinearMap.comp M.subtype
  have h : FiniteTrace.onSpace (presentation v d).toLinearMap (presentation_range v d) =
      ∑ i, (a i).smulRight (x i) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change presentation v d (y : E) = M.subtype _
    simp only [presentation_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
      map_sum,map_smul]
    rfl
  rw [FiniteTrace.enlarge _ (presentation_range v d),h,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.trace_smulRight (a i) (x i)

end BMSZ.Theory.LeviExtension
