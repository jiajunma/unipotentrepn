import CombUnipotent.Homogeneous.DoublingStep

/-! # Realization of the two integral predictions in the finite comparison -/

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

open LiftClasses

include hd hb hr hG hp hn hz hw hs ht hu in
theorem geometric_steps :
    let ys := DualPart.momentDescent xs (finrank ℂ V)
    let zs := doubledOrbit b xs (finrank ℂ V)
    ∃ (D : AC.KGroup s ys →+ AC.KGroup (dualCover t) xs)
      (M : AC.KGroup (dualCover t) xs →+ AC.KGroup (dualCover r) zs),
      AC.OnGenerators D ∧ AC.OnGenerators M ∧
      ∀ (x : AC.KGroup s ys) (y₁ y₂ y₃ : AC.KGroup (dualCover t) xs)
        (z₁ z₂ z₃ : AC.KGroup (dualCover r) zs),
      DoublingStep (stabilizers (dualCover t) (orbitRanks P xs) y₁ y₂ y₃ (D x))
        (stabilizers (dualCover r) (orbitRanks R zs) z₁ z₂ z₃ (M y₁)) M := by
  intro ys zs
  obtain ⟨M,hM,_⟩ := (second_unique hr hG hp hw ht hu).2
  have hD := geometricLift_spec hd hG.1 hs ht
  exact ⟨_,M,hD,hM,DoublingStep.pair hd hb hr hG hp hn hz hD hM⟩

end BMSZ.Homogeneous
