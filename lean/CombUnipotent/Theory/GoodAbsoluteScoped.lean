import CombUnipotent.Theory.GoodAbsoluteAmbient

/-! # The selected integral, its marked cycle and the quotient identification -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Analysis.SectionTen Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Construction
variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {p : Paint (x :: xs)}
    {s : p.Realizes S} {u : p.tail.Realizes A} {hd : 2 ≤ S.sig.dim}
    {D : LocalData} (m : Summand D s u hd X)
    (a : S.toClassicalGroup.CoverData) (d : A.toClassicalGroup.CoverData)
    (hS : S.cycles = lines a (SquareRoot.orbit p))
    (hA : A.cycles = lines d (SquareRoot.orbit p.tail))
    (prev : Series p.tail X)
    [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] (ha : background A ∈ D.cycleStages)
    (hs : background S ∈ D.cycleStages)

include hA hS ha hs prev in
theorem scoped_step :
    Result (pickedTheta m).rep ∧
    S.cycles.has (pickedTheta m).rep.π p.cycle ∧ p.cycle ≠ 0 ∧
    ∃ (b : Witness X) (z : (pickedTheta m).Ambient (p.program s u hd) b),
      OnFamily m b ∧ Moments S A x 0 z.matrix.matrix.integrand ∧
      (pickedTheta m).Identifies z.matrix ∧
      A.cycles.has (pickedTheta m).input (Analysis.SectionTen.source A.cycle p.before) := by
  obtain ⟨_,hp,r⟩ := prev.verified.1.induction
  have hc := make_characters s u hd m.F m.last X m.tests m.same m.d
  have fr : FamilyRow D s u (pickedTheta m) :=
    ⟨hc,fun h ↦ False.elim (by omega),fun _ ↦ ⟨m.scope,
      fixed_rows s u hd m.F m.same a hS m.tests m.readings hp m.principal m.last m.d⟩⟩
  have rd := (fr.model d hA a hS r).data hs ha prev ⟨d,_,hA⟩
  obtain ⟨la,ls,⟨th⟩,_⟩ := rd.large hd
  obtain ⟨b,z,hb,hz,he⟩ := ambient m a d hS hA prev la ls
  obtain ⟨hr,hi⟩ := z.advance (hc.actions s u hd la ls) th hp r
  exact ⟨hr,s.cycle ▸ hr.cycle,s.cycle ▸ hr.visible,b,z,hb,hz,hi _,he⟩

end BMSZ.Theory.GoodAbsolute
