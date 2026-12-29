import CombUnipotent.Homogeneous.FreeMarking
import CombUnipotent.Homogeneous.RegularTransfer

/-! # The free abelian group of actual admissible orbit data -/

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

open Orbit.MYD _root_.ILS
variable {γ : RootType} {E F : ILS} {η : G →* ℂ} {ν : H →* ℂ}
  {a : (source C xs).points}
  {e : Cycle.Datum s ((source C xs).matrix a)}
  {d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j)}
  {v : AC.KGroup (dualCover t) xs}
  {m : MarkedCycle}


variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (hb : Realizes P b) (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  (hc : Correction (dualCover t) ν)

open Stabilizer

abbrev DataGroup (s : Cover G C) (xs : DualPart) := classicalAOD s xs →₀ ℤ

abbrev dataClass (hs : AC.ClassicalCover s) (h : Realizes C b) (xs : DualPart) :
    DataGroup s xs →ₗ[ℤ] (orbitBundles s xs).K :=
  assembleInt hs h ((orbitRanks_placed C xs).index s)

abbrev dataMarks (hs : AC.ClassicalCover s) (h : Realizes C b) (xs : DualPart)
    (hc : Correction s η) : DataGroup s xs →ₗ[ℤ] MarkedCycle :=
  integralLabels hs h ((orbitRanks_placed C xs).index s) hc

theorem dataClass_injective (h : Realizes C b) :
    Function.Injective (dataClass hs h xs) :=
  assembleInt_injective hs h _

theorem dataClass_single (h : Realizes C b)
    (e : Stabilizer.Data s (orbitRanks C xs)) :
    classicalOrder hs xs (dataClass hs h xs
      (Finsupp.single (classicalDatum hs h xs e) 1)) = atom e.2 := by
  rw [dataClass,assembleInt,Finsupp.linearCombination_single,one_smul]
  exact integralLine_datum hs h _ e

theorem dataMarks_single (h : Realizes C b) (hc : Correction s η)
    (e : Stabilizer.Data s (orbitRanks C xs)) :
    dataMarks hs h xs hc (Finsupp.single (classicalDatum hs h xs e) 1) =
      Finsupp.single (encode ((orbitRanks_placed C xs).index s) h hc e) 1 := by
  rw [dataMarks,integralLabels_single,classicalDatum,label_datum]

include hd hr hs ht hb hv hc in
theorem data_lift_line (z : classicalAOD s (DualPart.momentDescent xs (finrank ℂ V))) :
    ∃ u : DataGroup (dualCover t) xs, (∀ y, 0 ≤ u y) ∧
      dataClass (dual_classical ht) hb xs u =
        transfer hs ht (geometricLift hd hr hs ht)
          (dataClass hs (hb.dual hd) _ (Finsupp.single z 1)) := by
  obtain ⟨⟨i,e⟩,rfl⟩ := (classicalDatum hs (hb.dual hd) _).surjective z
  have h := lift_line hd hr hv ht hb (geometricLift_spec hd hr hs ht) e
  let J := (orbitRanks_placed P xs).index (dualCover t)
  obtain ⟨m,hm⟩ := paired_exists hb J hc h
  obtain ⟨u,hu,he,_⟩ := paired_decompose (dual_classical ht) hb J hc _ hm
  refine ⟨u,hu,(classicalOrder (dual_classical ht) xs).injective ?_⟩
  exact he.trans ((transfer_at hs ht (geometricLift hd hr hs ht) _).trans
    (congrArg (geometricLift hd hr hs ht) (dataClass_single hs (hb.dual hd) ⟨i,e⟩))).symm

end BMSZ.Homogeneous
