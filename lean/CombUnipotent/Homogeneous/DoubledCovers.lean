import CombUnipotent.Homogeneous.Lemma104

/-! # The actual consecutive covers used in Section 10 -/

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

open Analysis.RootDensity Stabilizer.SquareRoot Analysis.Symplectic
variable (hv : Valid b.dual C.gradingSignature.1 C.gradingSignature.2)
  (hpv : Valid b P.gradingSignature.1 P.gradingSignature.2)

omit [FiniteDimensional ℂ U] in
include hw hv hpv hz in
theorem last_valid : Valid b.dual R.gradingSignature.1 R.gradingSignature.2 := by
  have h₁ := P.gradingSignature_sum
  have h₂ := C.gradingSignature_sum
  rw [hz]
  cases b <;> simp only [Analysis.Kind.dual,Analysis.RootDensity.Valid,kappa,quaternionic,Orbit.orthogonal,
    Bool.false_eq_true,ite_true,ite_false,eqPair,Prod.fst_add,Prod.snd_add] at hv hpv ⊢ <;> omega

include hb hr hw hv hpv hz in
theorem last_classical : AC.ClassicalCover (pairTarget P R b.dual) :=
  target_classical hr (hb.dual hr.symm) (by rwa [dual_dual]) (last_valid hz hw hv hpv)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
include hz in
theorem middle_identification :
    HEq (dualCover (pairTarget C P b)) (pairSource P R b.dual) := by
  have h := heq_of_eq (middle_cover P b.dual hz)
  cases b <;> exact h

end BMSZ.Homogeneous
