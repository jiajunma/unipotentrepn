import CombUnipotent.Analysis.IntegralCycleFamilyChartSeries
import CombUnipotent.Theory.FamilyCompletion

/-! # The parabolic comparison on a registered row -/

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
  (hg : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) X.π)
  (z : ClassicalGroup.Family.ParabolicSeries T X)

include hA r hg z in
/-- Read the partition, support and cycle from the immediately preceding
row of the same painting program. -/
theorem chart_sections : ClassicalGroup.Family.CompactSeries T X :=
  z.compact T (p.program s u hd).setup (p.program s u hd).member a (preceding s u hd a hA r) r hg

include hA r hexp hc hg z in
theorem parabolic_principal : PrincipalAt s u hd T.family X :=
  compact_principal s u hd T a hA r hexp hc (chart_sections s u hd T a hA r hg z)

include scope hA r hexp hc hg z in
theorem row_of_parabolic
    (b : S.toClassicalGroup.CoverData) (hS : S.cycles = lines b (SquareRoot.orbit p))
    (hp : Predecessor A) : ∃ t : Theta S X x, FamilyRow D s u t :=
  row_of_compact s u hd T same last d scope a hA r hexp hc (chart_sections s u hd T a hA r hg z)
    b hS hp

end BMSZ.Theory
