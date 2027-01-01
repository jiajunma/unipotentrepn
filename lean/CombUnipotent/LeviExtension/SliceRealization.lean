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

/-- Realize the completed image by the expanded image equations. -/
theorem slice_realization
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (T : End ℂ V) (xs : DualPart) (k : ℕ) :
    ∃ e : image_completion T xs k b ≃ₐ[ℂ] (MvPowerSeries ι ℂ ⧸ (image_equations T xs k b).map (expand_at_zero ι ℂ).toRingHom),
      ∀ a, e (image_class T xs k b a) = Ideal.Quotient.mk _ ((expand_at_zero ι ℂ) a) := by
  have : IsAdicComplete ((MvPolynomial.idealOfVars ι ℂ).map (expand_at_zero ι ℂ).toRingHom)
      (MvPowerSeries ι ℂ) := by rw [expansion_ideal]; infer_instance
  obtain ⟨e, he⟩ := quotient_completion (u := expand_at_zero ι ℂ) expansion_powers
    (image_equations T xs k b)
  exact ⟨e, fun a => he a⟩

end BMSZ.Theory.LeviExtension.Effective
