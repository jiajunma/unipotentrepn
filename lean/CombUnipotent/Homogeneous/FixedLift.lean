import CombUnipotent.Homogeneous.FixedData

/-! # The geometric theta map between fixed classical spaces -/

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

omit [FiniteDimensional ℂ W] in
theorem source_projection (C : ClassicalSpace V) (P : ClassicalSpace W) (b : Analysis.Kind) :
    (dataCover C b.dual).rep = (pairSource C P b).rep := rfl

omit [FiniteDimensional ℂ V] in
theorem target_projection (C : ClassicalSpace V) (P : ClassicalSpace W) (b : Analysis.Kind) :
    (dualCover (pairTarget C P b)).rep = (dataCover P b).rep := rfl

/-- In (4.22) pass through the two powers of the vacuum prescribed by the
pair. Return to the fixed normalization after the geometric lift. -/
def fixedLift :
    FixedData C b.dual (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℤ] FixedData P b xs :=
  let a := source_classical hd hb hw hz
  let d := target_classical hd hb hw hz
  let w := theta_vacua hd hb hw hz
  let f := changeData (source_projection C P b)
    (dataCover_correction _ _) w.left (dataCover_classical _ _) a (hb.dual hd)
  let g := changeData (target_projection C P b)
    w.right (dataCover_correction _ _) (dual_classical d) (dataCover_classical _ _) hb
  g.comp ((liftData hd hr a d hb hw hz w).comp f)

include hp hxs in
theorem fixedLift_marks (u : FixedData C b.dual (DualPart.momentDescent xs (finrank ℂ V))) :
    fixedMarks hb xs (fixedLift hd hb hw hz hr u) =
      MYD.formula b xs C.gradingSignature P.gradingSignature
        (fixedMarks (hb.dual hd) _ u) := by
  dsimp only [fixedLift,fixedMarks,LinearMap.comp_apply]
  rw [changeData_marks,liftData_marks hd hr _ _ hb hw hz hp hxs,changeData_marks]

theorem fixedLift_nonneg {u : FixedData C b.dual (DualPart.momentDescent xs (finrank ℂ V))}
    (hu : ∀ z, 0 ≤ u z) (y : fixedPoints P b xs) : 0 ≤ fixedLift hd hb hw hz hr u y := by
  dsimp only [fixedLift,LinearMap.comp_apply]
  apply changeData_nonneg
  apply liftData_nonneg
  exact changeData_nonneg _ _ _ _ _ _ hu

end BMSZ.Homogeneous
