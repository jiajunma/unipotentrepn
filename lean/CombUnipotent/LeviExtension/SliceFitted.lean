import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceColumns
import CombUnipotent.LeviExtension.SliceComplex
import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.OrbitChartLinear
import CombUnipotent.Orbit.Eigenflag.RegularDeterminant

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V} {ys : DualPart}
    {ι α : Type} [Finite ι] [Finite α]
    {b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {a c : ι → TrivSqZeroExt ℂ ℂ}
    {p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)}
    {w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ)}
    {W : α → MvPolynomial ι ℂ}
    {d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V}
    {j : End ℂ V →ₗ[ℂ] (C.g × ℂ)}
    {u : α → TrivSqZeroExt ℂ ℂ}
    {D : ILS}
open BMSZ.ClassicalSpace.PolarOrbit
set_option maxHeartbeats 1800000

/-- Complex compact conjugation preserves all the signed rows. -/
theorem slice_fitted
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hf : Fits C T D)
    (A : End ℂ V)
    (he : IsUnit A)
    (hB : ∀ v z, C.B (A v) (A z) = C.B v z)
    (hS : C.S * A = A * C.S)
    (ha : (conjugated A T) ∈ C.p) :
    Fits C (conjugated A T) D := by
  have hcols : HasColumns (conjugated A T) ys := slice_columns hc A he
  have hrows :=
    (Graded.same_iff (C := C) ht ha hc.nilpotent hcols.nilpotent).mpr
      ⟨unit_equiv he, slice_complex A he hB hS, (conjugated_equiv he T).symm⟩
  intro n a hsign
  exact (hf n a hsign).trans (hrows n a hsign)

end BMSZ.Theory.LeviExtension.Effective
