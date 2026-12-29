import CombUnipotent.Homogeneous.DeterminantSquare

/-! # Source and target twists of the geometric map -/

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
open _root_.ACResult

include hp hxs

theorem twist_before (hD : C.d = 1) (he : C.ε = 1) (p q : ℕ)
    (u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))) :
    dataMarks (dual_classical ht) hb xs w.right (liftData hd hr hs ht hb hw hz w
      (twistData hs (hb.dual hd) hD p q u)) =
      MYD.formula b xs C.gradingSignature P.gradingSignature
        (linearTwist ((-1)^p) ((-1)^q) (dataMarks hs (hb.dual hd) _ w.left u)) := by
  rw [liftData_marks hd hr hs ht hb hw hz hp hxs w,
    twistData_marks hs (hb.dual hd) hD he p q w.left]

theorem twist_after (hD : P.d = 1) (he : P.ε = 1) (p q : ℕ)
    (u : DataGroup s (DualPart.momentDescent xs (finrank ℂ V))) :
    dataMarks (dual_classical ht) hb xs w.right
        (twistData (dual_classical ht) hb hD p q (liftData hd hr hs ht hb hw hz w u)) =
      linearTwist ((-1)^p) ((-1)^q) (MYD.formula b xs C.gradingSignature P.gradingSignature
        (dataMarks hs (hb.dual hd) _ w.left u)) := by
  rw [twistData_marks (dual_classical ht) hb hD he p q w.right,
    liftData_marks hd hr hs ht hb hw hz hp hxs w]

end BMSZ.Homogeneous
