import CombUnipotent.AC.ReesTopReading
import CombUnipotent.Analysis.IntegralCycleReflectionReading

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Orbit
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
    {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
variable [IsNoetherian (Poly V) M] (d : Compatible s v) (hr : Rational s (compactOp d))

/-- A layer contributes the full dimension of its ordinary fibre at the chosen orbit. -/
theorem weak_layerClass (n : ℕ) (i : (orbitRanks Q xs).points) :
    Stabilizer.weak s (orbitRanks Q xs) (layerClass d hr n i) =
      Finsupp.single i.val
        (finrank ℂ (Fibre (Layer M (output Q xs) n)
          ((orbitRanks Q xs).matrix i)) : ℤ) := by
  classical
  letI : Module.Finite (Poly V) (power M (output Q xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  letI := finite_fibre (Layer M (output Q xs) n)
    ((orbitRanks Q xs).matrix i)
  simp only [layerClass, Stabilizer.weak, LinearMap.comp_apply]
  rw [Stabilizer.weak_ofAction]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end BMSZ.AC.Rees
