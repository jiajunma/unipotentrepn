import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceCompact
import CombUnipotent.LeviExtension.SliceStay
import CombUnipotent.LeviExtension.SliceFamilyValue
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

/-- The equations on the selected prime vanish locally along the entire signed chart. -/
theorem slice_family_path
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hf : Fits C T D)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hk : ∀ x, d x ∈ C.k)
    (s : MvPolynomial ι ℂ)
    (f : MvPolynomial ι ℂ)
    (hD : f ∈ principalEquations (signedValue (ys := ys) (D := D) b) s)
    (hs : MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) s ≠ 0) :
    near_zero w (fun x ↦ MvPolynomial.aeval (b (signedPath T d j x + (⟨T, ht.1⟩, (0 : ℂ)))) f = 0) := by
  refine (((orbit_chart_regular w d C hk).and
    (slice_compact (w := w) (d := d) ht hk)).and
    (slice_stay (w := w) (d := d) (j := j) (b := b) ht s hs)).mono ?_
  intro x hx
  rcases hx with ⟨⟨⟨he, hB⟩, ha⟩, hs'⟩
  have hS : C.S * motion d x = motion d x * C.S :=
    orbit_chart_linear d C hk x
  simpa only [signedPath] using
    (slice_family_value (b := b) ht hc hf hj s f hD (motion d x)
      he hB hS ha (by simpa only [signedPath] using hs'))

end BMSZ.Theory.LeviExtension.Effective
