import CombUnipotent.Analysis.IntegralPolarCover
import CombUnipotent.LeviExtension.IncidencePathMap
import CombUnipotent.LeviExtension.WittMiddle
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations

/-! # Conjugation transport identifies the quotient power ranks -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open ClassicalSpace ClassicalSpace.PolarOrbit Levi

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {xs : DualPart} {Z : Module.End ℂ V} {a : ℂ}
    {y : Module.End ℂ (middle Q E)}

/-- Conjugation transport identifies the quotient power ranks. -/
theorem incidence_path_rank (hE : Isotropic Q E) (ht : Z ∈ Q.g) (hi : ∀ x ∈ E, Z x ∈ E) (hmid : ∀ x : middle Q E, Z x = (y x : V)) (hy : HasColumns y xs) : ∀ i, residualRank Q Z E i = ranks xs i := by
  have ht' : HasColumns (hE.mid ht hi) xs := by
    rw [incidence_path_map hE ht hi hmid]
    exact hy
  have hq : HasColumns (quotientEnd hi (stable_perp ht hi)) xs := by
    simpa [mid] using ht'.conj hE.middleEquiv
  intro i
  exact (quotient_rank hi (stable_perp ht hi) i).symm.trans (hq i)

end BMSZ.Theory.LeviExtension.CompactBase
