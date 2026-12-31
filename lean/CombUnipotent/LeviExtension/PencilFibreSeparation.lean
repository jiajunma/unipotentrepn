import CombUnipotent.LeviExtension.PencilResidualPositive
import CombUnipotent.LeviExtension.PencilResidualLeft
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Specialize both residual estimates at the zero fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Y : ∀ i, End ℂ (A.row i)) (δ : Bool)

/-- Specialize both residual estimates at the zero fibre. -/
theorem pencil_fibre_separation (hl : δ = true → 0 < l)
    (hy : ∀ i, Y i ≠ 0 ↔ i.val = 0 ∧ δ = true) :
    δ = true → ∀ Z : End ℂ V,
      H.e.conj (sumMap Y) - (-(H.e.conj (sumMap Y))) ≠ ⁅Z,H.X⁆ ∧
        -(H.e.conj (sumMap Y)) - H.e.conj (sumMap Y) ≠ ⁅Z,H.X⁆ := by
  intro hδ
  let i₀ : Fin l := ⟨0, hl hδ⟩
  have hne : Y i₀ ≠ 0 := (hy i₀).mpr ⟨rfl, hδ⟩
  intro Z
  exact ⟨pencil_residual_positive H Y i₀ rfl hne Z,
    pencil_residual_left H Y i₀ rfl hne Z⟩

end BMSZ.Theory.LeviExtension.Effective
