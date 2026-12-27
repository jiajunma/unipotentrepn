import CombUnipotent.Analysis.OpenCellCompactFrameFamily

/-! # Complex determinant and continuity of the Siegel character -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : D.Paper V)


def complexDet : P →* ℂ where
  toFun p := LinearMap.det (E.complexBlock (S.A p))
  map_one' := by
    rw [S.A_one,show E.complexBlock D.eye = 1 from LinearMap.ext (Quaternionic.eye E),map_one]
  map_mul' p q := by
    rw [S.A_mul,show E.complexBlock (D.left (S.A p) (S.A q)) =
      E.complexBlock (S.A p) * E.complexBlock (S.A q) from
        LinearMap.ext (Quaternionic.comp E _ _),map_mul]

theorem complexDet_ne (p : P) : S.complexDet E p ≠ 0 :=
  ((Group.isUnit p).map (S.complexDet E)).ne_zero

theorem top_cont : Continuous S.top :=
  continuous_const.clm_comp (S.proper.continuous.clm_comp continuous_const)

theorem complexDet_cont : Continuous (S.complexDet E) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let b := Module.finBasis ℂ V
  let f := fun p ↦ LinearMap.toMatrix b b (E.complexBlock (S.A p))
  have h : Continuous f := by
    apply continuous_matrix
    intro i j
    let w := ((b.coord i).restrictScalars ℝ).comp E.e.symm.toLinearMap
    refine (w.continuous_of_finiteDimensional.comp
      (S.top_cont.clm_apply (continuous_const (y := E.e (b j))))).congr ?_
    intro p
    change _ = LinearMap.toMatrix b b (E.complexBlock (S.A p)) i j
    rw [LinearMap.toMatrix_apply,E.block_apply]
    rfl
  exact h.matrix_det.congr fun p ↦ LinearMap.det_toMatrix b (E.complexBlock (S.A p))

theorem complexDet_smul {p q : P} {c : ℝ} (h : S.A p = c • S.A q) :
    S.complexDet E p = (c:ℂ)^Module.finrank ℂ V * S.complexDet E q := by
  have h₀ : E.complexBlock (S.A p) = (c:ℂ) • E.complexBlock (S.A q) := by
    apply LinearMap.ext
    intro x
    rw [E.block_apply,LinearMap.smul_apply,E.block_apply,h,Complex.coe_smul,← map_smul]
    rfl
  change LinearMap.det (E.complexBlock (S.A p)) = _
  rw [h₀,LinearMap.det_smul]
  rfl

end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
