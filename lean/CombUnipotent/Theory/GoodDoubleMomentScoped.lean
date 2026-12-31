import CombUnipotent.Theory.GoodDoubleMomentRate

/-! # All terms at the pairing of the actual principal-series comparison -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open GoodAbsolute (pickedTheta OnFamily Moments)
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
theorem comparison :
    Result (pickedTheta m).rep ∧
    S.cycles.has (pickedTheta m).rep.π p.cycle ∧ p.cycle ≠ 0 ∧
    ∃ (b : Witness X) (z : (pickedTheta m).Ambient (p.program s u hd) b),
      OnFamily m b ∧ Uniform (p.program s u hd) m.F b ∧
      Moments S A x 0 z.matrix.matrix.integrand ∧ (pickedTheta m).Identifies z.matrix := by
  obtain ⟨r,hc,hv,b,z,hb,hz,hi,_⟩ := GoodAbsolute.scoped_step m a d hS hA prev ha hs
  exact ⟨r,hc,hv,b,z,hb,uniform (s.successor u) _ m.F b,hz,hi⟩

end BMSZ.Theory.GoodDoubleMoment
