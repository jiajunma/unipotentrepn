import CombUnipotent.Homogeneous.LineCondition

/-! # The equivariant orbit line representing a Section 8 datum -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}

variable [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)

abbrev familyBundles (s : Cover G C) (O : OrbitRanks V xs) :=
  algebraic (Stabilizer.groupAt s O) (Stabilizer.coordinates s) (cosetRing s O)

def orbitLine (e : Cycle.Datum s (O.matrix i)) : ClassicalBundle O s :=
  associatedBundle (classical_family O hs) (Stabilizer.entry (Stabilizer.line_regular e))

theorem orbitLine_fibre (e : Cycle.Datum s (O.matrix i)) :
    (orbitLine hs e).fibre (classical_family O hs) = Stabilizer.entry (Stabilizer.line_regular e) :=
  associated_fibre _ _

theorem orbitLine_base (e : Cycle.Datum s (O.matrix i)) : (orbitLine hs e).base = i := rfl

theorem orbitLine_rank (e : Cycle.Datum s (O.matrix i)) : (orbitLine hs e).n = 1 :=
  finrank_self ℂ

theorem orbitLine_action (e : Cycle.Datum s (O.matrix i)) (g : Stabilizer.groupAt s O i)
    (v : (orbitLine hs e).space) :
    (orbitLine hs e).action.act g.val (orbitLine hs e).basepoint v = e.action g.val • v := by
  have he := classical_bundle_action O hs (Stabilizer.entry (Stabilizer.line_regular e)) g
  rw [show (orbitLine hs e).action.act g.val (orbitLine hs e).basepoint = _ from he]
  change Stabilizer.coords ℂ (e.action g.val • (Stabilizer.coords ℂ).symm v) = _
  rw [map_smul]
  exact congrArg (fun w : Fin (finrank ℂ ℂ) → ℂ ↦ e.action g.val • w)
    ((Stabilizer.coords ℂ).apply_symm_apply v)

theorem orbitLine_admissible (e : Cycle.Datum s (O.matrix i)) :
    AdmissibleBundle (orbitLine hs e) := by
  rw [admissible_fibre_iff hs,orbitLine_fibre,admissible_entry_iff]
  exact line_admissible hs e

theorem orbitLine_genuine (e : Cycle.Datum s (O.matrix i)) (g : G) (hg : g ∈ s.rep.ker)
    (y : (orbitLine hs e).point) (v : (orbitLine hs e).space) :
    (orbitLine hs e).action.act g y v = s.vacuum g • v :=
  (orbitLine_admissible hs e).2.1 g hg y v

end BMSZ.Homogeneous
