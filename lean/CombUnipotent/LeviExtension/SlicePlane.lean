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

/-- Isometric transport of a central incidence at time zero. -/
theorem slice_plane (ht : T ∈ C.p) (hP : admissible C T xs k P)
    (A : End ℂ V) (h : IsUnit A)
    (hi : ∀ v w, C.B (A v) (A w) = C.B v w) :
    ∃ Q, incidence C xs k (conjugated A T) 0 Q := by
  rw [conjugated_equiv h T]
  have h0 : incidence C xs k T 0 P := (incidence_zero (P := P) ht.1).mpr hP
  have hf : unit_equiv h ∈ C.isometryGroup := by
    change ∀ v w, C.B (A v) (A w) = C.B v w
    exact hi
  refine ⟨P.map (unit_equiv h).toLinearMap, ?_⟩
  exact h0.transport (f := unit_equiv h) hf

end BMSZ.Theory.LeviExtension.Effective
