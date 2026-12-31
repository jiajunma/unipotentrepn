import CombUnipotent.Theory.GoodIntegralRepresentative

/-! # All six good-parity families carry the computed integral form -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}

variable (g : GoodPacket M C) (h : OrbitInput xs (root s)) (z : Signs) (t : Labels xs s z)

def source : Paint xs :=
  if q : quaternionic s then (starInput h q z t).p
  else ordinaryPaint (nodeEquiv h (Bool.eq_false_iff.mpr q) z t.1).val

def twist : Fin 2 := t.2.castLE (twists_le xs s)

theorem star_twist (q : quaternionic s) : twist z t = 0 := by
  have h1 : twists xs s = 1 := by
    cases s <;> first | contradiction | simp [twists]
  have h2 : t.2.val < 1 := lt_of_lt_of_eq t.2.isLt h1
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h2)

def Matched (M : LiftPlan) (C : Charts T) (s : Kind) (z : Signs)
    (a : T.A) (v : MarkedCycle) (p : Paint xs) (e : Fin 2) : Prop :=
  ∃ R : Representative M C xs s z a v, R.p = p ∧ R.e = e

theorem at_label :
    Matched M C s z (g.lift h z t).val (GoodPacket.prediction h z t)
      (source h z t) (twist z t) := by
  unfold source GoodPacket.lift GoodPacket.prediction
  split_ifs with hq
  · let q := starInput h hq z t
    have hp := g.star.models q.p (q.kind.symm ▸ hq)
    rw [star_twist z t hq]
    refine Representative.exists_of_presents q.p 0 q.kind q.sign ?_ ?_ ?_
    · unfold twists
      split <;> decide
    · exact q.prediction
    · rw [FinalTwist.zero]
      exact hp
  · let p := nodeEquiv h (Bool.eq_false_iff.mpr hq) z t.1
    have he : (twist z t).val < twists xs p.val.kind := by
      rw [p.property.1]
      exact t.2.isLt
    exact Representative.exists_of_presents (ordinaryPaint p.val) (twist z t)
      p.property.1 p.property.2 t.2.isLt (ordinary_cycle p.val _) (g.ordinary.presents p.val _ he)

theorem at_cycle :
    ∃ R : Representative M C xs s z (g.lift h z t).val (C.ac xs s z (g.lift h z t).val),
      R.p = source h z t ∧ R.e = twist z t := by
  rw [(g.theorem_3_16_a h z t).cycle]
  exact at_label g h z t

include g h in
theorem at_class {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
    [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
    [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
    [hGeometricCut : Fact (LocalData.GeometricCutOn D)] (hs : T.SourceUnique)
    (a : Full D (C.Unip xs s z) xs s z) (b : C.Unip xs s z) :
    ∃ t : Labels xs s z, g.lift h z t = b ∧
      ∃ R : Representative M C xs s z b.val (C.ac xs s z b.val),
        R.p = source h z t ∧ R.e = twist z t := by
  obtain ⟨t,rfl⟩ := (g.theorem_3_16 h z hs a).bijective.surjective b
  exact ⟨t,rfl,at_cycle g h z t⟩

end BMSZ.Theory.GoodIntegral
