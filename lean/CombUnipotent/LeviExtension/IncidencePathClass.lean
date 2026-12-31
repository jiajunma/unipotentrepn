import CombUnipotent.Analysis.IntegralPolarCover
import CombUnipotent.LeviExtension.IncidencePathBase
import CombUnipotent.LeviExtension.IncidencePathRank
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # Residual ranks give the isotropic-middle incidence package -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {Z : Module.End ℂ V} {a : ℂ}
    {y : Module.End ℂ (middle Q E)}

/-- Residual ranks give the isotropic-middle incidence package. -/
theorem incidence_path_class (hE : Isotropic Q E) (ht : Z ∈ Q.g) (hleft : ∀ x ∈ E, Z x = a • x) (hmid : ∀ x : middle Q E, Z x = (y x : V)) (hy : HasColumns y xs) : incidence Q xs (finrank ℂ E) Z a E := by
  have hi : ∀ x ∈ E, Z x ∈ E := incidence_path_base hleft
  have hres : ∀ i, residualRank Q Z E i = ranks xs i :=
    incidence_path_rank hE ht hi hmid hy
  exact ⟨ht, hE.null, rfl, hleft, fun i => le_of_eq (hres i)⟩

end BMSZ.Theory.LeviExtension.CompactBase
