import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations
import CombUnipotent.Orbit.Eigenflag.ImageCompletion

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
    {Z : Set (C.g × ℂ)}
    {xs : DualPart} {k : ℕ} {P : Submodule ℂ V}
set_option maxHeartbeats 1400000

/-- The image equations vanish after restriction to the chosen intersection. -/
theorem slice_equation (hs : Z ⊆ incidence_image C T xs k) :
    (image_equations T xs k b).map (expand_at_zero ι ℂ).toRingHom ≤
      Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b Z)) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  have hf' : f ∈ vanishing_set b Z := by
    intro y hy
    exact (mem_image_equations (C := C)).mp hf y (hs hy)
  change expand_at_zero ι ℂ f ∈ Ideal.span ((expand_at_zero ι ℂ) '' vanishing_set b Z)
  exact Ideal.subset_span (Set.mem_image_of_mem (expand_at_zero ι ℂ) hf')

end BMSZ.Theory.LeviExtension.Effective
