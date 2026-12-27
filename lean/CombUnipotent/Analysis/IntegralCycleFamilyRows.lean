import CombUnipotent.Analysis.IntegralCycleFamilyEntry
import CombUnipotent.Analysis.IntegralCycleReflectionSeries
import CombUnipotent.Analysis.IntegralTenRealForms

/-! # The family comparison from the preceding painted row -/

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

variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A}
  {p : Paint (x :: xs)} (s : p.Realizes S) (u : p.tail.Realizes A)
  (a : S.toClassicalGroup.CoverData) (d : A.toClassicalGroup.CoverData)
  (T : InductionStep.Theta S X x) (h : T.Characters p) (hd : 2 ≤ S.sig.dim)

/-- Inputs still required on this row. The two upper bounds are proved
from the preceding filtration and the actual compact choices. -/
def PrincipalRows (P : Program S A) : Prop :=
  (∃ b : Witness X, T.Source P b) →
    ∃ (b : Witness X) (U R : ClassicalGroup)
      (F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind P.orbit A.signs),
      T.Source P b ∧ T.Selected P F ∧ Tests F ∧ Readings F ∧ F.PrincipalData X.π b.pair A.cycle

/-- The two statements carried by induction. -/
def Ready (p : Paint xs) (d : A.toClassicalGroup.CoverData) (X : Smooth A) : Prop :=
  Series p X ∧ pairedAt d (orbit p) X

theorem ready_along {p : Paint xs} (v : Along p d X) : Ready p d X := v.verified

variable (v : Ready p.tail d X)

include v

theorem input (hd : 2 ≤ S.sig.dim) :
    onOrbit d (DualPart.momentDescent (p.program s u hd).orbit (A.signs.1+A.signs.2)) X.π
      A.cycle := by
  have he := orbit_source s u hd
  rw [A.dimension_eq] at he
  change onOrbit d (DualPart.momentDescent (p.program s u hd).orbit A.sig.dim) X.π A.cycle
  rw [he]
  exact ⟨paint_free u,v.2⟩

theorem forms (hF : PrincipalRows T (p.program s u hd)) :
    T.RealForms (p.program s u hd) := by
  intro hv
  obtain ⟨b,U,R,F,hb,he,ht,hc,hp⟩ := hF hv
  exact ⟨b,U,R,F,hb,he,family F d (p.program s u hd).setup ht hc
    (built_admits v.1.verified.1) (input s u d v hd) b.pair A.order,hp⟩

include h in
/-- Recover the actual filtration on the chosen entry and apply the last
determinant factor of (3.16). Only the smaller representation has been
identified before applying the family comparison. -/
theorem paired_output (hF : PrincipalRows T (p.program s u hd))
    (hA : CharacterLaw A) (hS : CharacterLaw S) :
    pairedAt a (orbit p) T.rep := by
  let B := p.program s u hd
  obtain ⟨_,h₀,r⟩ := v.1.verified.1.induction
  obtain ⟨c⟩ := r.unitary
  obtain ⟨b,U,R,F,hb,he,ht,hc,hp⟩ :=
    hF ⟨c,T.source_data B c (h.actions s u hd hA hS) h₀ r⟩
  have hm := input s u d v hd
  have hu := built_admits v.1.verified.1
  have hg := family F d B.setup ht hc hu hm b.pair A.order
  obtain ⟨m⟩ := T.selected_ambient B F he hb hg hp
  have hz : (m.first B.index).full = predicted B :=
    (m.comparison.equalities B.setup B.member B.index B.in_tests).1.2.1
  have hv := entry F d B.setup ht hc hu hm ⟨B.index,B.in_tests⟩
  rw [show F.entry ⟨B.index,B.in_tests⟩ = T.entry from he] at hv
  have hh : S.cycles.has (Symplectic.full T.Ω T.input) (predicted B) := hz ▸ m.full
  obtain ⟨_,L,f,_,hz'⟩ := hv a hh
  rw [← orbit_target s u hd]
  exact output_pair ((orbitRanks_placed S.space B.orbit).index (SquareRoot.fixed S)) (fixed_covers a)
    (fixed_normal S) (fixed_correction S) T h s u hd (doubles S a.finite) (fun _ ↦ rfl)
    ⟨L,f,hz'⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
