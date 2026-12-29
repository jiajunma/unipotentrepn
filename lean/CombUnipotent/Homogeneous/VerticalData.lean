import CombUnipotent.Homogeneous.FreeComparison

/-! # Restriction of the marking maps to the fibres in (9.30) -/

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

theorem dataMarks_fibre (h : Realizes C b) (hη : Correction s η)
    (u : DataGroup s xs) :
    dataMarks hs h xs hη u ∈ fibreSpan b xs C.gradingSignature := by
  let J := (orbitRanks_placed C xs).index s
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | single z n =>
    obtain ⟨E,hE,hT,hl⟩ := label_mem hs h J hη z
    have hx := J.slice (baseOrbit hs h J z)
    have hc := (orbitRanks C xs).column _ (baseOrbit hs h J z).prop
    have he : generator E ∈ fibreSpan b xs C.gradingSignature :=
      fibreSpan_mem ⟨E,hT,shape_of_fit hx hc hE,(signature_eq hx hc.nilpotent hE).symm,rfl⟩
    rw [dataMarks,integralLabels_single,← hl]
    have h' := Submodule.smul_mem _ n he
    rwa [generator,Finsupp.smul_single,smul_eq_mul,mul_one] at h'

def vertical (hs : AC.ClassicalCover s) (h : Realizes C b) (xs : DualPart)
    (hη : Correction s η) :
    DataGroup s xs →ₗ[ℤ] fibreSpan b xs C.gradingSignature :=
  (dataMarks hs h xs hη).codRestrict _ (dataMarks_fibre hs h hη)

theorem vertical_injective (h : Realizes C b) (hη : Correction s η) :
    Function.Injective (vertical hs h xs hη) := by
  intro u v he
  exact dataClass_injective hs h ((assembleInt_eq_iff hs h ((orbitRanks_placed C xs).index s)
    hη u v).mpr (congrArg Subtype.val he))

end BMSZ.Homogeneous
