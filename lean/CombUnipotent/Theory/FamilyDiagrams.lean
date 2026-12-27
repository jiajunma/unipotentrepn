import CombUnipotent.Analysis.IntegralCycleFamilyWeakRallis
import CombUnipotent.Theory.FamilyNative

/-! # Register an oscillator family with its canonical weak cycle -/

noncomputable section
namespace BMSZ.Theory
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

open FamilyBounds

variable {p : Paint (x :: xs)} (s : p.Realizes S) (u : p.tail.Realizes A)
  (hd : 2 ≤ S.sig.dim) {U R : ClassicalGroup}
  (T : FamilyBounds.Weak.Diagrams A.toClassicalGroup U R S.sig.kind
    (p.program s u hd).orbit A.signs (picked (p.program s u hd)))
  (same : T.S (picked (p.program s u hd)) = S.toClassicalGroup)
  (last : Last p S)
  (d : Differential (S := S) (place T.family _ same) (incoming s u hd T.family) X)
  (scope : RegisteredRow D (make s u hd T.family X same d T.tests last))
  {r : Result X} (sections : ConjugateSections s u hd T.family r)

/-- The characters, the two bounded assignments and the weak cycle
comparison come from the oscillator diagrams. -/
def NativeRow.of_diagrams : NativeRow D s u hd r where
  U := U
  R := R
  F := T.family
  same := same
  tests := T.tests
  readings := T.readings
  last := last
  d := d
  scope := scope
  sections := sections

include scope sections in
theorem row_of_diagrams
    (a : A.toClassicalGroup.CoverData) (hA : A.cycles = lines a (SquareRoot.orbit p.tail))
    (b : S.toClassicalGroup.CoverData) (hS : S.cycles = lines b (SquareRoot.orbit p))
    (hp : Predecessor A) : ∃ t : Theta S X x, FamilyRow D s u t :=
  ((NativeRow.of_diagrams s u hd T same last d scope sections).summand a hA).row b hS hp

end BMSZ.Theory
