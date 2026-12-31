import CombUnipotent.Theory.GoodIntegralBarPrincipal
import CombUnipotent.Theory.ActualIntegralAlong

/-! # A single prescribed metric for Sections 6, 7 and 10 -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds

open Construction Orbit.MYD

variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A}
  {p : Paint (x :: xs)} (s : p.Realizes S) (u : p.tail.Realizes A)
  (hd : 2 ≤ S.sig.dim) {U R : ClassicalGroup}
  (F : A.Family U R S.sig.kind (p.program s u hd).orbit A.signs)
  (t : Theta S X x) (w : Witness X)

/-- The same source form is used in the principal series, the two
ambient averages and the new positive form. -/
structure Prepared : Prop where
  selected : t.Selected (p.program s u hd) F
  principal : F.PrincipalData X.π (Bar.pair w) A.cycle
  readings : IntegralReadings s u hd F X (Bar.witness w)
  series : Series p t.rep
  result : Result t.rep
  exists_integral : Nonempty (t.Integral w)
  lifted : ∃ (z : t.Ambient (p.program s u hd) (Bar.witness w)) (v : Witness t.rep),
    ∀ I : t.Integral w, t.Identifies I ∧ Agrees I z.matrix ∧
      Descends I v ∧ Descends z.matrix v

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
    (a : A.toClassicalGroup.CoverData) (ea : A.cycles = lines a (SquareRoot.orbit p.tail))
    (b : S.toClassicalGroup.CoverData) (eb : S.cycles = lines b (SquareRoot.orbit p))

include ea eb in
theorem prepare (hs : background S ∈ D.cycleStages) (ha : background A ∈ D.cycleStages)
    (reg : RegisteredRow D t) (c : t.Characters p)
    (he : t.Selected (p.program s u hd) F) (ht : AmbientTests F) (hr : FixedReadings F)
    (prev : Series p.tail X) (d : F.PrincipalData X.π (Bar.pair w) A.cycle) :
    Prepared s u hd F t w := by
  obtain ⟨_,hp,r⟩ := prev.verified.1.induction
  have hA := characterLaw_reset ha
  have hS := characterLaw_reset hs
  have hc := c.actions s u hd hA hS
  have hg := actual_uppers s u hd F a ea ht hr r (Bar.witness w)
  obtain ⟨ho,⟨m⟩⟩ := t.actual_ambient _ F he (t.source_data _ (Bar.witness w) hc hp r) hg d
  have hq := Paper.Howe.actual_row s u hd F he ⟨a,_,ea⟩ prev
  obtain ⟨th⟩ := actual_theory s u hd b eb reg hc m hq
  have hrow : t.RowData s u :=
    ⟨c,fun h ↦ False.elim (by omega),fun _ ↦
      ⟨hA,hS,⟨th⟩,fun _ ↦ ⟨Bar.witness w,⟨m⟩⟩⟩⟩
  obtain ⟨o,i,v,q⟩ := bar_step th hc hp r m
  exact ⟨he,d,readings_of_outputs s u hd F ht ho,.next s u t hrow prev,o,i,m,v,q⟩

end BMSZ.Theory.GoodIntegral
