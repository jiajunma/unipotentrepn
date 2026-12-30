import CombUnipotent.AC.ReesWeakAxes
import CombUnipotent.AC.ReesWeakUnique

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {R : Type} [Ring R] [Algebra ℂ R]
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (xs : DualPart)

/-- The weak reading of the same reduction is unique for the prescribed symbol map. -/
theorem fibreReads_iff_of_reads {W : ModuleCat.{0} R} {w : SYD.Cycle} (hw : fibreReads ι xs W w) (c : SYD.Cycle) : fibreReads ι xs W c ↔ c = w := by
  letI := Module.compHom W (algebraMap ℂ R)
  letI := Module.compHom W (ambient ι)
  letI : IsScalarTower ℂ (Poly V) W := complex_tower ι W
  exact reads_iff_of_reads (orbitRanks Q xs) hw c

end BMSZ.AC.Rees
