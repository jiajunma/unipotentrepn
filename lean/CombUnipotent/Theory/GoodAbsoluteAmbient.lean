import CombUnipotent.Theory.GoodAbsoluteMarked

/-! # Absolute convergence for the actual pair selected by doubling -/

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

include hA hS prev in
theorem ambient (la : CharacterLaw A) (ls : CharacterLaw S) :
    ∃ (b : Witness X) (z : (pickedTheta m).Ambient (p.program s u hd) b),
      OnFamily m b ∧ Moments S A x 0 z.matrix.matrix.integrand ∧
        A.cycles.has (pickedTheta m).input (Analysis.SectionTen.source A.cycle p.before) := by
  obtain ⟨_,hp,r⟩ := prev.verified.1.induction
  obtain ⟨hc,_,_,b,hb⟩ := marked m hp
  have h := hc.actions s u hd la ls
  obtain ⟨hu,hw⟩ := from_result s u d hd hA r
  have he := make_selected s u hd m.F m.last X m.tests m.same m.d m.readings a hS
  have geo := FamilyBounds.family m.F d (p.program s u hd).setup
    (tests_of_ambient m.F m.tests) (fixed_readings m.F m.readings) hu hw b.pair A.order
  have source : (pickedTheta m).Source (p.program s u hd) b := by
    obtain ⟨ho,hr⟩ := (s.successor u).over hp
    obtain ⟨I,_⟩ := hb.pairing
    exact ⟨r.nonzero,r.cycle,r.simple,r.genuine,h.cycle r,
      (pickedTheta m).input_simple r.simple,(pickedTheta m).input_genuine r.genuine,
      twist_unitary _ b.form,(pickedTheta m).bound_input b,ho,hr,⟨I⟩⟩
  obtain ⟨z⟩ := (pickedTheta m).selected_ambient _ m.F he source geo hb.principal
  refine ⟨b,z,hb,hb.all _,?_⟩
  rw [← (p.twists s u hd).1]
  exact source.twisted

end BMSZ.Theory.GoodAbsolute
