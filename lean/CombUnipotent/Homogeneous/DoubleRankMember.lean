import CombUnipotent.Homogeneous.DoubleRankCoefficients
import CombUnipotent.Homogeneous.SecondGeometric
import CombUnipotent.Homogeneous.GeometricAdmissibility

/-! # The actual pair of geometric lifts through an intermediate real form -/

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

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]

abbrev DoubleMap (s : Cover G C) (r : Cover K R) (b : Analysis.Kind) (xs : DualPart) :=
  GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ]
    GroupOf (dualCover r) (doubledOrbit b xs (finrank ℂ V))

/-- A composition before the source tests. Both geometric maps
use the *same* intermediate space and opposite vacuum characters
on its cover. No rank or induction condition is imposed. -/
def DoubleGeometric (hs : AC.ClassicalCover s) (hu : AC.ClassicalCover r)
    (b : Analysis.Kind) (xs : DualPart) (p : Signs) (T : DoubleMap s r b xs) : Prop :=
  ∃ (W H : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
    (_ : Group H) (P : ClassicalSpace W) (t : Cover H P) (ht : AC.ClassicalCover t)
    (D : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs)
    (M : GroupOf (dualCover t) xs →ₗ[ℂ] GroupOf (dualCover r) (doubledOrbit b xs (finrank ℂ V))),
    P.IsHoweDual C ∧ Realizes P b ∧ R.IsHoweDual P ∧ xs.sum = finrank ℂ W ∧
      P.gradingSignature = p ∧
      Geometric s t (DualPart.momentDescent xs (finrank ℂ V)) xs D hs ht ∧
      Geometric (dualCover t) r xs (doubledOrbit b xs (finrank ℂ V)) M (dual_classical ht) hu ∧
      T = M.comp D

/-- On each given intermediate space the two canonical maps
of (4.18)–(4.20) do provide such a composition. -/
theorem double_geometric_exists [FiniteDimensional ℂ W] (hd : P.IsHoweDual C)
    (hb : Realizes P b) (hr : R.IsHoweDual P) (hG : Good b xs (finrank ℂ V))
    (hp : Partition (Orbit.orthogonal b) xs) (hw : xs.sum = finrank ℂ W)
    (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t) (hu : AC.ClassicalCover r) :
    ∃ T, DoubleGeometric hs hu b xs P.gradingSignature T := by
  obtain ⟨M,hM,_⟩ := second_geometric hr hG hp hw ht hu
  exact ⟨_,W,H,_,_,_,_,P,t,ht,_,M,hd,hb,hr,hw,rfl,orbitLift_geometric hd hG.1 hs ht,hM,rfl⟩

end BMSZ.Homogeneous
