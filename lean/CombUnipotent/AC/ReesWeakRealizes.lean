import CombUnipotent.AC.ReesWeakAxes
import CombUnipotent.AC.ReesWeakLayers

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q) {R : Type} [Ring R] [Algebra ℂ R]
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ) (xs : DualPart)
    (X : ModuleCat.{0} R)

/-- Realization on any reduction gives its weak reading for the very
same coordinate action, with all ideal layers retained. -/
theorem realizes_reads {z : KGroup s xs} (hz : realizes s ι u xs X z) :
    fibreReads ι xs X (Stabilizer.weak s (orbitRanks Q xs) z) := by
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X (ambient ι)
  letI : IsScalarTower ℂ (Poly V) X := complex_tower ι X
  obtain ⟨hn, d, hr, m, hm, hzlayers, -⟩ := hz
  letI := hn
  change (orbitRanks Q xs).reads X (Stabilizer.weak s (orbitRanks Q xs) z)
  exact weak_of_layers d hr hm z hzlayers

end BMSZ.AC.Rees
