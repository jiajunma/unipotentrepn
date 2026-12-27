import CombUnipotent.Analysis.IntegralCycleFamilyCompletionSeries
import CombUnipotent.Theory.FamilySummands

/-! # A registered row using the compact finite comparison -/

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
  (a : A.toClassicalGroup.CoverData) (hA : A.cycles = lines a (SquareRoot.orbit p.tail))
  (r : Result X) (hexp : Bar.Exponentials A)
  (hc : ∃ b : Witness X, Bar.Sobolev b)
  (z : ClassicalGroup.Family.CompactSeries T X)

include hA r hexp hc z in
theorem compact_principal : PrincipalAt s u hd T.family X := by
  intro hβ
  obtain ⟨b,hb⟩ := hc
  exact ⟨Bar.witness b,z.principal T (p.program s u hd).setup (p.program s u hd).member a
    (preceding s u hd a hA r) r b hb hexp hβ⟩

/-- Both branches use the preceding row and a single choice of norm.
In the residual branch only the compact finite module is compared. -/
def Summand.of_compact : Summand D s u hd X where
  U := U
  R := R
  F := T.family
  same := same
  tests := T.tests
  readings := T.readings
  last := last
  d := d
  scope := scope
  principal := compact_principal s u hd T a hA r hexp hc z

include scope hA r hexp hc z in
theorem row_of_compact
    (b : S.toClassicalGroup.CoverData) (hS : S.cycles = lines b (SquareRoot.orbit p))
    (hp : Predecessor A) : ∃ t : Theta S X x, FamilyRow D s u t :=
  (Summand.of_compact s u hd T same last d scope a hA r hexp hc z).row b hS hp

end BMSZ.Theory
