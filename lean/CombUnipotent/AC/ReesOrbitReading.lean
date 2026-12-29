import CombUnipotent.AC.ReesOrbitProjection
import CombUnipotent.AC.Transfer

/-! # The integral class supported on a single full stabilizer
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
    {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}

/-- The endomorphism that retains just the chosen base orbit, without
taking dimensions or restricting the stabilizer. -/
def atOrbit (s : Cover G Q) (i : (orbitRanks Q xs).points) : KGroup s xs →+ KGroup s xs :=
  project (Stabilizer.groupAt s (orbitRanks Q xs)) (Stabilizer.coordinates s) i

theorem orbit_ext {x y : KGroup s xs}
    (h : ∀ i, atOrbit s (xs := xs) i x = atOrbit s i y) : x = y :=
  project_ext (Stabilizer.groupAt s (orbitRanks Q xs)) (Stabilizer.coordinates s) h

theorem orbit_reduced (d : Compatible s v) (i : (orbitRanks Q xs).points) :
    atOrbit s i (reducedClass d xs) =
      Stabilizer.read _ (Stabilizer.coordinates s) i
        (fun g x ↦ Stabilizer.representation d i g x) := by
  unfold reducedClass atOrbit
  apply project_sum
  intro j
  exact project_formula (Stabilizer.groupAt s (orbitRanks Q xs)) (Stabilizer.coordinates s)
    i j (fun g x ↦ Stabilizer.representation d j g x)

end BMSZ.AC.Rees
