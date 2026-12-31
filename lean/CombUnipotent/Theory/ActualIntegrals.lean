import CombUnipotent.Analysis.IntegralTenActualDoubled
import CombUnipotent.Theory.FamilySummands

/-! # The concrete two-average assertion on an actual painted row -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X : Smooth A} {x : ℕ} {xs : DualPart}

variable {p : Paint (x :: xs)} (s : p.Realizes S) (u : p.tail.Realizes A)
  (hd : 2 ≤ S.sig.dim) {U R : ClassicalGroup}
  (F : A.Family U R S.sig.kind (p.program s u hd).orbit A.signs)

set_option maxHeartbeats 2400000 in
/-- Every test, including the optional determinant translate, uses the
actual two integrals and their weighted presentation in the doubled group. -/
structure IntegralReadings (X : Smooth A) (w : Witness X) : Prop where
  phase : AmbientTests F
  outputs : F.Outputs X.π w.pair A.order A.cycle
  ambient : ∀ k, ∀ Z : (F.d k).Integrals (F.γ k) X.π w.pair A.order, F.Doubled k Z
  weak : ∀ k, ∀ Z : (F.d k).Integrals (F.γ k) X.π w.pair A.order,
    F.W.has (weighted (choice U k.val.2)
      ((Analysis.Symplectic.target (F.d k).second).onQuotient Z.I.left))
      (Analysis.SectionTen.target S.sig.kind (p.program s u hd).orbit A.signs A.cycle k.val)

theorem readings_of_outputs {w : Witness X} (ht : AmbientTests F)
    (h : F.Outputs X.π w.pair A.order A.cycle) :
    IntegralReadings s u hd F X w :=
  ⟨ht,h,h.doubled (p.program s u hd).setup (p.program s u hd).member ht,h.weak ht⟩

/-- The induction conclusion, with the family retained in the statement. -/
structure IntegralStep (t : Theta S X x) : Prop where
  selected : t.Selected (p.program s u hd) F
  read : ∃ w : Witness X, IntegralReadings s u hd F X w
  series : Series p t.rep
  result : Result t.rep
  identify : ∀ w : Witness X, Nonempty (t.Integral w) ∧
    ∀ J : t.Integral w, t.Identifies J

end BMSZ.Theory
