import CombUnipotent.Theory.GoodDifferentialLift

/-! # A single choice of infinitesimal action before all sources -/

noncomputable section

namespace BMSZ.Theory.GoodDifferential
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD

variable {S A : Stage} (f : First S.toClassicalGroup A.toClassicalGroup)

/-- Input only on the oscillator. Both actions here are already
part of the comparison with the transfer of central characters. -/
structure OscillatorAction (S A : Stage) (f : First S.toClassicalGroup A.toClassicalGroup) where
  target : S.R →ₐ[ℂ] Module.End ℂ (Model f.l)
  source : A.R →ₐ[ℂ] Module.End ℂ (Model f.l)
  left : InductionStep.Compatible S.dirs (Analysis.Symplectic.target f.Ω).act target
  right : InductionStep.Compatible A.dirs (rightAction f.Ω) source
  op : Antipode A.dirs
  transpose : A.center.Transpose op

namespace OscillatorAction

variable (a : OscillatorAction S A f) (χ : UnitaryCharacter A.G) (X : Smooth A)

def differential : FamilyBounds.Differential (S := S) f χ X where
  d := lift f.Ω a.left (χ.twist X.π)
  compat := compatible f.Ω a.left (χ.twist X.π)

theorem canonical (d : FamilyBounds.Differential (S := S) f χ X) :
    d = a.differential f χ X := by
  have h : d.d = (a.differential f χ X).d :=
    unique f.Ω a.left (χ.twist X.π) d.d d.compat
  have ext {p q : FamilyBounds.Differential (S := S) f χ X} (he : p.d = q.d) : p = q := by
    cases p
    cases q
    cases he
    rfl
  exact ext h

end OscillatorAction

end BMSZ.Theory.GoodDifferential
