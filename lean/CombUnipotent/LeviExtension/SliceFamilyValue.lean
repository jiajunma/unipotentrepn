import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SlicePosition
import CombUnipotent.LeviExtension.SliceFamilyMem
import CombUnipotent.LeviExtension.SliceColumns
import CombUnipotent.LeviExtension.SliceFitted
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

/-- The component equation vanishes at each nearby compact conjugate. -/
theorem slice_family_value
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hf : Fits C T D)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (s : MvPolynomial ι ℂ)
    (f : MvPolynomial ι ℂ)
    (hD : f ∈ principalEquations (signedValue (ys := ys) (D := D) b) s)
    (A : End ℂ V)
    (he : IsUnit A)
    (hB : ∀ v z, C.B (A v) (A z) = C.B v z)
    (hS : C.S * A = A * C.S)
    (ha : (conjugated A T) ∈ C.p)
    (hs : MvPolynomial.aeval (b (j ((conjugated A T) - T) + (⟨T, ht.1⟩, (0 : ℂ)))) s ≠ 0) :
    MvPolynomial.aeval (b (j ((conjugated A T) - T) + (⟨T, ht.1⟩, (0 : ℂ)))) f = 0 := by
  rw [slice_position ht hj (conjugated A T) ha] at hs ⊢
  exact slice_family_mem ha (slice_columns hc A he) (slice_fitted ht hc hf A he hB hS ha) s f hD hs

end BMSZ.Theory.LeviExtension.Effective
