import CombUnipotent.Homogeneous.HorizontalMarks
import CombUnipotent.Homogeneous.ThetaVacua

/-! # Proposition 9.4 on all six geometric and marked groups -/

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

/-- The top arrow defined by the geometric quotient. -/
def liftData :
    DataGroup s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℤ] DataGroup (dualCover t) xs :=
  dataTransfer hd hr hs ht hb (w.squares hd hb hw hz) w.right

/-- Proposition 9.4 with the actual integral orbit classes and the
corrected target vacuum and deficits in (9.31). -/
theorem proposition_9_4 :
    (vertical (dual_classical ht) hb xs w.right).comp (liftData hd hr hs ht hb hw hz w) =
      (horizontal hd hb hp hxs).comp
        (vertical hs (hb.dual hd) (DualPart.momentDescent xs (finrank ℂ V)) w.left) := by
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact marked_transfer hd hr hs ht hb (w.squares hd hb hw hz) w.right w.left
    (φ := MYD.formula b xs C.gradingSignature P.gradingSignature)
    (w.line hd hr ht hb hw hz hp hxs (geometricLift_spec hd hr hs ht)) u

include hp hxs in
theorem liftData_marks (u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))) :
    dataMarks (dual_classical ht) hb xs w.right (liftData hd hr hs ht hb hw hz w u) =
      MYD.formula b xs C.gradingSignature P.gradingSignature
        (dataMarks hs (hb.dual hd) _ w.left u) :=
  congrArg Subtype.val (LinearMap.congr_fun (proposition_9_4 hd hr hs ht hb hw hz hp hxs w) u)

theorem liftData_class (u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))) :
    dataClass (dual_classical ht) hb xs (liftData hd hr hs ht hb hw hz w u) =
      transfer hs ht (geometricLift hd hr hs ht) (dataClass hs (hb.dual hd) _ u) :=
  dataTransfer_class hd hr hs ht hb _ _ u

end BMSZ.Homogeneous
