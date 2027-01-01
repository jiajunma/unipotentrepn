import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SlicePrincipalMem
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

/-- Evaluation of a principal component equation at a fitted point. -/
theorem slice_family_mem
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hf : Fits C T D)
    (s : MvPolynomial ι ℂ)
    (f : MvPolynomial ι ℂ)
    (hD : f ∈ principalEquations (signedValue (ys := ys) (D := D) b) s)
    (hs : MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) s ≠ 0) :
    MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) f = 0 := by
  let u : signedFamily C ys D := ⟨⟨T, ht.1⟩, ⟨ht, hc, hf⟩⟩
  exact (slice_principal_mem (signedValue (ys := ys) (D := D) b) s f).mp hD u hs

end BMSZ.Theory.LeviExtension.Effective
