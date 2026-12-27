import CombUnipotent.Analysis.IntegralCycleFamilyDualSeries
import CombUnipotent.Theory.FamilyDiagrams

/-! # Principal series data from the compact topology of a preceding row -/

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
  (z : ClassicalGroup.Family.RowSeries T X)

include hA hexp hc z in
theorem series_sections : ConjugateSections s u hd T.family r := by
  obtain ⟨b,hb⟩ := hc
  exact ⟨b,z.rallis T (p.program s u hd).setup r (preceding s u hd a hA r) b hb hexp⟩

/-- The induction hypothesis is used solely at the preceding row. -/
def NativeRow.of_series : NativeRow D s u hd r :=
  .of_diagrams s u hd T same last d scope (series_sections s u hd T a hA r hexp hc z)

include scope hA r hexp hc z in
theorem row_of_series
    (b : S.toClassicalGroup.CoverData) (hS : S.cycles = lines b (SquareRoot.orbit p))
    (hp : Predecessor A) : ∃ t : Theta S X x, FamilyRow D s u t :=
  ((NativeRow.of_series s u hd T same last d scope a hA r hexp hc z).summand a hA).row b hS hp

end BMSZ.Theory
