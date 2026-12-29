import CombUnipotent.Homogeneous.UniqueComplexLift

/-! # Integral and complex geometric lifts on the doubled orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}
  {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {v : AC.KGroup (dualCover t) xs}
  {L : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs}

open Stabilizer

open SYD
variable {U K : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Group K]
  {R : ClassicalSpace U} {r : Cover K R} {zs : DualPart}
  (hd : P.IsHoweDual C) (hb : Realizes P b)
  (hr : R.IsHoweDual P)
  (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
  (hn : 2 ≤ xs.sum)
  (hz : R.gradingSignature = C.gradingSignature + eqPair (kappa b xs.sum (finrank ℂ V)))
  {a : (source C xs).points}

open AC.Bundles
variable (hw : xs.sum = finrank ℂ W)
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t) (hu : AC.ClassicalCover r)
  {L₁ : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
    AC.KGroup (dualCover t) xs}
  {L₂ : AC.KGroup (dualCover t) xs →+
    AC.KGroup (dualCover r) (doubledOrbit b xs (finrank ℂ V))}
  {D : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs}
  {M : GroupOf (dualCover t) xs →ₗ[ℂ] GroupOf (dualCover r) (doubledOrbit b xs (finrank ℂ V))}

include hr hG hp hw ht hu

omit [FiniteDimensional ℂ V] in
theorem second_unique :
    LiftUnique (dualCover t) r xs (doubledOrbit b xs (finrank ℂ V)) := by
  have h' : DualPart.RegularDescent (doubledOrbit b xs (finrank ℂ V)) (finrank ℂ W) :=
    hw ▸ (hG.doubled_good hp).1
  exact padded_transfer hr h' (dual_classical ht) hu (second_shape_eq hG hp hw)

omit [FiniteDimensional ℂ V] in
/-- Existence and uniqueness on the actual complex groups of (4.9). -/
theorem second_geometric :
    ∃! M : GroupOf (dualCover t) xs →ₗ[ℂ] GroupOf (dualCover r)
        (doubledOrbit b xs (finrank ℂ V)),
      Geometric (dualCover t) r xs (doubledOrbit b xs (finrank ℂ V)) M
        (dual_classical ht) hu :=
  complex_lift (dual_classical ht) hu (second_unique hr hG hp hw ht hu)

omit hw ht hu in
include hd hb hn hz in
theorem integral_second (h₁ : AC.OnGenerators L₁) (h₂ : AC.OnGenerators L₂)
    (x : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)))
    {y : AC.KGroup (dualCover t) xs} (hy : 0 ≤ y) (hle : y ≤ L₁ x) (he : L₂ y = 0) : y = 0 :=
  consecutive_detection hd h₁ h₂ (doubling_incidence hd hb hr hG hp hn hz) x hy hle he

end BMSZ.Homogeneous
