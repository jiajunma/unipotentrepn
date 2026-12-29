import CombUnipotent.Homogeneous.Proposition94
import CombUnipotent.Homogeneous.GeometricAdmissibility

/-! # The canonical sum in the complex orbit group and the geometric lift -/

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
  (hb : Realizes P b)
  (hw : Analysis.RootDensity.Valid b.dual C.gradingSignature.1 C.gradingSignature.2)
  (hz : Analysis.RootDensity.Valid b P.gradingSignature.1 P.gradingSignature.2)
  (hp : Partition (BMSZ.Orbit.orthogonal b) xs) (hxs : xs.sum = finrank ℂ W)

open Stabilizer

variable (w : ThetaVacua s t b η ν)

/-- Sum the actual complex classes with the given integral coefficients. -/
def dataValue (s : Cover G C) (xs : DualPart) :
    DataGroup s xs →ₗ[ℤ] Classes (orbitBundles s xs) :=
  Finsupp.linearCombination ℤ Subtype.val

theorem dataValue_single (z : classicalAOD s xs) :
    dataValue s xs (Finsupp.single z 1) = z.val := by
  rw [dataValue,Finsupp.linearCombination_single,one_smul]

theorem dataValue_eq (h : Realizes C b) (u : DataGroup s xs) :
    dataValue s xs u = (1 : ℂ) ⊗ₜ[ℤ] dataClass hs h xs u := by
  induction u using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,TensorProduct.tmul_zero]
  | add _ _ hx hy => rw [map_add,map_add,TensorProduct.tmul_add,hx,hy]
  | single z n =>
    rw [dataValue,Finsupp.linearCombination_single,dataClass,assembleInt,
      Finsupp.linearCombination_single,TensorProduct.tmul_smul,integralLine_complex]

theorem dataValue_lift (u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))) :
    dataValue (dualCover t) xs (liftData hd hr hs ht hb hw hz w u) =
      orbitLift hd hr hs ht (dataValue s _ u) := by
  rw [dataValue_eq (dual_classical ht) hb,dataValue_eq hs (hb.dual hd),
    liftData_class,orbitLift,transferComplex_tmul]

theorem liftData_nonneg {u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))}
    (h : ∀ z, 0 ≤ u z) (y : classicalAOD (dualCover t) xs) :
    0 ≤ liftData hd hr hs ht hb hw hz w u y :=
  dataTransfer_nonneg hd hr hs ht hb _ _ h y

end BMSZ.Homogeneous
