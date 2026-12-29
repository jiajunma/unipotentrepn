import CombUnipotent.Homogeneous.FixedLift

/-! # The geometric lift and the marked algorithm for any good pair of shapes -/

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

variable (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hp : Partition (BMSZ.Orbit.orthogonal b) xs) (hxs : xs.sum = finrank ℂ W)

theorem fixedMarks_fibre (u : FixedData P b xs) :
    fixedMarks hb xs u ∈ fibreSpan b xs P.gradingSignature :=
  dataMarks_fibre _ hb _ u

include hp hxs in
theorem fixedLift_good (hg : Orbit.Good b xs (finrank ℂ V))
    (u : FixedData C b.dual (DualPart.momentDescent xs (finrank ℂ V))) :
    fixedMarks hb xs (fixedLift hd hb hw hz hg.1 u) =
      MYD.liftMap b P.gradingSignature (fixedMarks (hb.dual hd) _ u) := by
  rw [fixedLift_marks hd hb hw hz _ hp hxs]
  have h : Orbit.Good b xs (C.gradingSignature.1 + C.gradingSignature.2) := by
    rwa [C.gradingSignature_sum]
  have hv : fixedMarks (hb.dual hd) _ u ∈
      fibreSpan b.dual (DualPart.momentDescent xs
        (C.gradingSignature.1 + C.gradingSignature.2)) C.gradingSignature := by
    rw [C.gradingSignature_sum]
    exact fixedMarks_fibre _ u
  exact (formula_good h hp (P.gradingSignature_sum.trans hxs.symm) hb.row.allowed hv).1

end BMSZ.Homogeneous
