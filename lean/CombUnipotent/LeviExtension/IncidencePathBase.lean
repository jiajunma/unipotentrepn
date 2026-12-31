import CombUnipotent.Analysis.IntegralPolarCover
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # Scalar invariance follows directly from hleft -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {Z : Module.End ℂ V} {a : ℂ}
    {y : Module.End ℂ (middle Q E)}

/-- Scalar invariance follows directly from hleft. -/
theorem incidence_path_base (hleft : ∀ x ∈ E, Z x = a • x) : ∀ x ∈ E, Z x ∈ E := by
  intro x hx
  rw [hleft x hx]
  exact E.smul_mem a hx

end BMSZ.Theory.LeviExtension.CompactBase
