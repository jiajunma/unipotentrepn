import CombUnipotent.LeviExtension.PencilDoubleProjection
import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.Orbit.Eigenflag.SignedTerms

/-! # Transport the row bound to the moment descent and apply projection -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}

/-- Transport the row bound to the moment descent and apply projection. -/
theorem pencil_limit_range (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hu : first (cols Y) = first (momentDescent xs j)) : kappa ξ xs.sum j < rows Y → orthogonal ξ.dual = true ∧ rows Y = kappa ξ xs.sum j + 1 := by
  rw [← first_cols Y, hu]
  exact pencil_double_projection h hp

end BMSZ.Theory.LeviExtension.Effective
