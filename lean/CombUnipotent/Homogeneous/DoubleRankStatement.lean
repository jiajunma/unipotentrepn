import CombUnipotent.Homogeneous.Lemma104
import CombUnipotent.Homogeneous.LiftRank

/-! # The rank at a second orbit on arbitrary complex bundle classes -/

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

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]

/-- The sum is over the fixed intermediate space. Empty incidence
gives zero. The different allowed signatures are summed later. -/
def incidentRank (t : Cover H P) (xs : DualPart) (l : (orbitRanks R zs).points) :
    GroupOf (dualCover t) xs →ₗ[ℂ] ℂ :=
  ∑ j : (orbitRanks P xs).points with (AC.incident R P j l).Nonempty, orbitRank (dualCover t) j

/-- The second rank assertion of the doubling calculation in 10.5.
Take the genuine geometric maps in (4.9), with both vacua. This
equality on the image of the first map is stated on all complex
classes, with no effectiveness, support on lines or simplicity
hypothesis. -/
def SecondRankFormula (s : Cover G C) (t : Cover H P) (r : Cover K R)
    (b : Analysis.Kind) (xs : DualPart) (hs : AC.ClassicalCover s)
    (ht : AC.ClassicalCover t) (hu : AC.ClassicalCover r) : Prop :=
  P.IsHoweDual C → Realizes P b → R.IsHoweDual P → Good b xs (finrank ℂ V) →
    Partition (Orbit.orthogonal b) xs → xs.sum = finrank ℂ W →
    ∀ (D : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs)
      (M : GroupOf (dualCover t) xs →ₗ[ℂ] GroupOf (dualCover r) (doubledOrbit b xs (finrank ℂ V))),
      Geometric s t (DualPart.momentDescent xs (finrank ℂ V)) xs D hs ht →
      Geometric (dualCover t) r xs (doubledOrbit b xs (finrank ℂ V)) M (dual_classical ht) hu →
      ∀ x l, orbitRank (dualCover r) l (M (D x)) = incidentRank t xs l (D x)

end BMSZ.Homogeneous
