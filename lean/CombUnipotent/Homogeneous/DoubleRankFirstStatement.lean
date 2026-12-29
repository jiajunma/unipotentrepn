import CombUnipotent.Homogeneous.DoubleRankSectors

/-! # First ranks for a fixed intermediate signature including both determinant tests -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The ordinary and switched terms of Proposition 10.5(b) are
taken over the same intermediate space. -/
def testedSource (b : Analysis.Kind) (hs : AC.ClassicalCover s) (ys : DualPart) :
    GroupOf s ys →ₗ[ℂ] GroupOf s ys :=
  if b = .C ∨ b = .M then LinearMap.id + determinantClass hs ys else LinearMap.id

/-- Number of copies of the source rank after adding the
specified terms at a single incident intermediate orbit. -/
def incidentFactor (b : Analysis.Kind) (xs : DualPart) (n : ℕ) : ℂ :=
  if (b = .C ∨ b = .M) ∧ n = xs.tail.sum then 2 else 1

def sourceRankAt (s : Cover G C) (ys : DualPart) (j : (orbitRanks P xs).points) :
    GroupOf s ys →ₗ[ℂ] ℂ :=
  ∑ i : (orbitRanks C ys).points with (AC.incident P C i j).Nonempty, orbitRank s i

/-- The first lift in T4 of the doubling calculation. In excess
one the two reflection quotients together give a single copy.
The second assertion includes every class in the opposite sector. -/
def FirstRankFormula (s : Cover G C) (t : Cover H P) (b : Analysis.Kind)
    (xs : DualPart) (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t) : Prop :=
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  P.IsHoweDual C → Realizes P b → Good b xs (finrank ℂ V) →
    ∀ D : GroupOf s ys →ₗ[ℂ] GroupOf (dualCover t) xs,
      Geometric s t ys xs D hs ht →
      (∀ x ∈ matchingSector hs ys, ∀ j,
        orbitRank (dualCover t) j (D (testedSource b hs ys x)) =
          incidentFactor b xs (finrank ℂ V) * sourceRankAt s ys j x) ∧
      (∀ x ∈ oppositeSector hs ys, D x = 0 ∧ D (determinantClass hs ys x) = 0)

end BMSZ.Homogeneous
