import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceTranslate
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

/-- Every translated signed conjugate with its transported plane lies in the projected incidence. -/
theorem slice_incidence (ht : T ∈ C.p)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (A : End ℂ V) (ha : A ∈ C.p)
    (hi : ∃ Q, incidence C xs k A 0 Q) :
    j (A - T) ∈ incidence_image C T xs k := by
  obtain ⟨Q, hQ⟩ := hi
  change ∃ P, incidence C xs k (T + (j (A - T)).1.val) (j (A - T)).2 P
  refine ⟨Q, ?_⟩
  obtain ⟨h₁, h₂⟩ := slice_translate (C := C) (T := T) (j := j) ht hj A ha
  rw [h₁, h₂]
  exact hQ

end BMSZ.Theory.LeviExtension.Effective
