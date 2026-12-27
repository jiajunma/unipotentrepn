import CombUnipotent.Analysis.IntegralCycleFamilyBar

/-! # Principal data from the conjugate smooth representation -/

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

/-- The external native section data are used on the preceding row and
its complex conjugate, with the norm of one of its unitary structures. -/
def ConjugateSections (r : Result X) : Prop :=
  letI : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace X.E := r.complete
  letI : UniformSpace (Bar X.E) := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup (Bar X.E) := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace (Bar X.E) := r.complete
  ∃ b : Witness X, F.Rallis X.π (Bar.action X) (Bar.pair b)

theorem conjugate_presentation (r : Result X) (z : ConjugateSections s u hd F r) :
    Nonempty (Presentation s u hd F r) := by
  obtain ⟨b,hb⟩ := z
  exact ⟨{ witness := Bar.witness b
           dualPoly := inferInstanceAs (PolynormableSpace ℂ (Bar X.E))
           dualCount := inferInstanceAs (FirstCountableTopology (Bar X.E))
           dualSep := inferInstanceAs (T2Space (Bar X.E))
           dualComplete := Bar.complete b r
           sections := hb }⟩

theorem principal (e : A.cycles = lines d (orbit p.tail)) (r : Result X)
    (z : ConjugateSections s u hd F r) : PrincipalAt s u hd F X := by
  obtain ⟨h⟩ := conjugate_presentation s u hd F r z
  exact from_presentation s u hd F d e r h

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
