import CombUnipotent.Homogeneous.PairVacua
import CombUnipotent.Homogeneous.DeterminantSquare

/-! # Free and geometric cycles at a fixed classical space -/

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



open Stabilizer Stabilizer.SquareRoot
open Analysis.Symplectic
variable (hd : P.IsHoweDual C) (hb : Realizes P b)
  (hw : Analysis.RootDensity.Valid b.dual C.gradingSignature.1 C.gradingSignature.2)
  (hz : Analysis.RootDensity.Valid b P.gradingSignature.1 P.gradingSignature.2)

abbrev fixedPoints (C : ClassicalSpace V) (b : Analysis.Kind) (xs : DualPart) :=
  classicalAOD (dataCover C b) xs

abbrev FixedData (C : ClassicalSpace V) (b : Analysis.Kind) (xs : DualPart) :=
  DataGroup (dataCover C b) xs

def fixedMarks (hb : Realizes C b) (xs : DualPart) :
    FixedData C b xs →ₗ[ℤ] MarkedCycle :=
  dataMarks (dataCover_classical C b) hb xs (dataCover_correction C b)

theorem fixedMarks_injective (hb : Realizes C b) :
    Function.Injective (fixedMarks hb xs) :=
  dataMarks_injective _ hb _

abbrev fixedValue (C : ClassicalSpace V) (b : Analysis.Kind) (xs : DualPart) :=
  dataValue (dataCover C b) xs

include hb in
theorem fixedValue_injective :
    Function.Injective (fixedValue P b xs) := by
  intro x y he
  have eq (u : FixedData P b xs) : fixedValue P b xs u =
      assemble (dataCover P b) _ (Finsupp.mapRange.addMonoidHom (Int.castAddHom ℂ) u) :=
    (dataValue_eq (dataCover_classical P b) hb u).trans
      (assembleInt_complex (dataCover_classical P b) hb _ u)
  rw [eq,eq] at he
  exact Finsupp.mapRange_injective (fun a : ℤ ↦ (a : ℂ)) Int.cast_zero Int.cast_injective
    (assemble_injective (dataCover_classical P b) hb
      ((orbitRanks_placed P xs).index (dataCover P b)) he)

theorem fixedValue_eq_iff (u v : FixedData P b xs) :
    fixedValue P b xs u = fixedValue P b xs v ↔ fixedMarks hb xs u = fixedMarks hb xs v :=
  (fixedValue_injective hb).eq_iff.trans (fixedMarks_injective hb).eq_iff.symm

end BMSZ.Homogeneous
