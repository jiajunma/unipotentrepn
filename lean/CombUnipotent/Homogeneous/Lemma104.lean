import CombUnipotent.Homogeneous.SecondGeometric

/-! # Lemma 10.4 on the complexified Grothendieck groups of homogeneous bundles -/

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

include hd hb hr hG hp hn hz hw in
/-- JAMS Lemma 10.4 on arbitrary effective classes in the groups of (4.9). -/
theorem lemma_10_4
    (hD : Geometric s t (DualPart.momentDescent xs (finrank ℂ V)) xs D hs ht)
    (hM : Geometric (dualCover t) r xs (doubledOrbit b xs (finrank ℂ V)) M
      (dual_classical ht) hu)
    {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ Homogeneous.actual (orbitBundles s (DualPart.momentDescent xs (finrank ℂ V))))
    {y : GroupOf (dualCover t) xs}
    (hy : (classOrder (orbitBundles (dualCover t) xs)).le 0 y)
    (hle : (classOrder (orbitBundles (dualCover t) xs)).le y (D x))
    (hneq : y ≠ 0) : M y ≠ 0 := by
  have h₁ : LiftUnique s t (DualPart.momentDescent xs (finrank ℂ V)) xs :=
    regular_transfer hd hG.1 hs ht
  have h₂ := second_unique hr hG hp hw ht hu
  obtain ⟨L,hL,rfl⟩ := integral_model hs ht h₁ hD
  obtain ⟨N,hN,rfl⟩ := integral_model (dual_classical ht) hu h₂ hM
  obtain ⟨a,_,rfl⟩ := actual_model hs hx
  rw [transfer_extend] at hle
  exact consecutive_complex hd hL hN (doubling_incidence hd hb hr hG hp hn hz)
    ht hu a hy hle hneq

end BMSZ.Homogeneous
