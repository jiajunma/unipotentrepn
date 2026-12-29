import CombUnipotent.Homogeneous.ReadAtQuotient
import CombUnipotent.Analysis.IntegralCycleStarOver
import CombUnipotent.MYD.StarMarkEquiv

/-! # Survival and uniqueness in the quaternionic cases -/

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
  (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  (ht : AC.ClassicalCover t) (hb : Realizes P b)
  (hc : Correction (dualCover t) ν)

variable (hq : quaternionic b) (vac : StarVacuum s t)
  (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
  (hxs : xs.sum = finrank ℂ W)

variable {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
  AC.KGroup (dualCover t) xs}

include hd hr hb hq vac in
theorem star_survival {x : Module.End ℂ W} {y : Module.End ℂ V}
    (hf : f ∈ P.polarization C) (hl : P.momentLeft C f = x) (hu : P.momentRight C f = y)
    (hx : HasColumns x xs) (hy : HasColumns y (DualPart.momentDescent xs (finrank ℂ V)))
    (e : Cycle.Datum s y) (r : Reading s y E 1 e.action) : Survives s f e.action := by
  subst x y
  exact survives_star r hd hf hx (fun n ↦ (hy n).le) hr (star_source hb hq hd) vac
    ((linear_iff r).mpr e.square)

include hb hq in
theorem star_marking (d : Cycle.Datum (dualCover t) ((orbitRanks P xs).matrix j))
    (hc : Correction (dualCover t) 1) (hF : Fits P ((orbitRanks P xs).matrix j) F)
    (hT : MYD.Typed b F) :
    F.marked = Stabilizer.encode ((orbitRanks_placed P xs).index (dualCover t)) hb hc ⟨j,d⟩ := by
  let J := (orbitRanks_placed P xs).index (dualCover t)
  obtain ⟨U,_,hu,ht,hl⟩ := Cycle.Datum.spec hb (J.slice j)
    ((orbitRanks P xs).column j j.prop).nilpotent hc d
  change F.marked = Cycle.Datum.label _ _ _ _ d
  have he : SYD.point F.unmark = SYD.point U.unmark :=
    (Stabilizer.orbit_of_fit J j hF).trans (Stabilizer.orbit_of_fit J j hu).symm
  rw [← hl,← hT.star_positive hq,← ht.star_positive hq,← positivePoint_eq,← positivePoint_eq,he]

end BMSZ.Homogeneous
