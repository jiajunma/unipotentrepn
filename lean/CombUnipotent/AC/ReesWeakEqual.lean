import CombUnipotent.AC.ReesWeakRealizes
import CombUnipotent.AC.ReesWeakFibre

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {R : Type} [Ring R] [Algebra ℂ R]
    (ι : Affine.RingOf Q →ₐ[ℂ] R) (xs : DualPart)
    {G H : Type} [Group G] [Group H] {s : Cover G Q} {t : Cover H Q}
    {u : G →* Rˣ} {v : H →* Rˣ} {W : ModuleCat.{0} R}

/-- Different actions realizing classes on the same reduction have the same weak cycle. -/
theorem weak_eq_of_realizes {z : KGroup s xs} {z' : KGroup t xs} (h : realizes s ι u xs W z) (h' : realizes t ι v xs W z') : Stabilizer.weak s (orbitRanks Q xs) z = Stabilizer.weak t (orbitRanks Q xs) z' := by
  have hW := realizes_reads t ι v xs W h'
  have hw := realizes_reads s ι u xs W h
  exact (fibreReads_iff_of_reads ι xs hW _).mp hw

end BMSZ.AC.Rees
