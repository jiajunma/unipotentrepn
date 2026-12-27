import CombUnipotent.Analysis.IntegralCycleFamilyRallis
import CombUnipotent.Analysis.IntegralCycleFamilyParameters

/-! # Native principal series at the exponent of the preceding row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot

variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {p : Paint (x :: xs)}
  (s : p.Realizes S) (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  {U R : ClassicalGroup} (F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind
    (p.program s u hd).orbit A.signs)
  (d : A.toClassicalGroup.CoverData)

/-- Only the preceding row enters here. The source class, its complete
topology, genuineness and the coefficient estimate are already available. -/
structure Presentation {X : Smooth A} (r : Result X) where
  witness : Witness X
  [dualPoly : PolynormableSpace ℂ witness.U]
  [dualCount : FirstCountableTopology witness.U]
  [dualSep : T2Space witness.U]
  dualComplete : @CompleteSpace witness.U (IsTopologicalAddGroup.rightUniformSpace _)
  sections :
    letI : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
    letI : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
    letI : CompleteSpace X.E := r.complete
    letI : UniformSpace witness.U := IsTopologicalAddGroup.rightUniformSpace _
    letI : IsUniformAddGroup witness.U := isUniformAddGroup_of_addCommGroup
    letI : CompleteSpace witness.U := dualComplete
    F.Rallis X.π witness.dual witness.pair

theorem preceding (e : A.cycles = lines d (orbit p.tail)) (r : Result X) :
    (assignment d (DualPart.momentDescent (p.program s u hd).orbit
      (A.signs.1+A.signs.2))).has X.π A.cycle := by
  have ha := r.cycle
  rw [e] at ha
  have he := orbit_source s u hd
  rw [A.dimension_eq] at he
  change (assignment d (DualPart.momentDescent (p.program s u hd).orbit A.sig.dim)).has
    X.π A.cycle
  rw [he]
  exact ha.1

set_option maxHeartbeats 1200000 in
theorem from_presentation (e : A.cycles = lines d (orbit p.tail)) (r : Result X)
    (h : Presentation s u hd F r) : PrincipalAt s u hd F X := by
  intro hβ
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.E := r.complete
  let : UniformSpace h.witness.U := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup h.witness.U := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace h.witness.U := h.dualComplete
  let := h.dualPoly
  let := h.dualCount
  let := h.dualSep
  exact ⟨h.witness,F.from_rallis (p.program s u hd).setup (p.program s u hd).member d
    (preceding s u hd d e r) r.genuine h.witness.paired h.witness.bound hβ h.sections⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
