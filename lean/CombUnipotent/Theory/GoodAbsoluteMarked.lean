import CombUnipotent.Theory.GoodAbsoluteFamily
import CombUnipotent.Theory.FamilySummands

/-! # The marked summand with the same source pairing as the principal series -/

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
open Construction BMSZ.Orbit.MYD
variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {p : Paint (x :: xs)}
    {s : p.Realizes S} {u : p.tail.Realizes A} {hd : 2 ≤ S.sig.dim}
    {D : LocalData} (m : Summand D s u hd X)

/-- This is the very oscillator and both characters in the definition
of the selected summand. -/
abbrev pickedTheta := make s u hd m.F X m.same m.d m.tests m.last

/-- Each condition concerns the same input pairing. No additional
compatibility is imposed on the principal-series realization. -/
structure OnFamily (b : Witness X) : Prop where
  principal : m.F.PrincipalData X.π b.pair A.cycle
  forms : ∀ k, Controlled S A x 0 X b (m.F.d k).first (m.F.γ k)
  smaller : S.sig.kind = .Cstar → ∀ {ι : Type} (Z : m.F.Residue ι) (r : ι)
    (χ : UnitaryCharacter A.G), Controlled S A x 2 X b (Z.d r).first χ
  pairing : ∃ I : (pickedTheta m).Integral b,
    0 < I.c ∧ Moments S A x 0 I.matrix.integrand
  all : ∀ I : (pickedTheta m).Integral b, Moments S A x 0 I.matrix.integrand

theorem onFamily {b : Witness X} (hb : m.F.PrincipalData X.π b.pair A.cycle) :
    OnFamily m b where
  principal := hb
  forms := family (s.successor u) _ m.F b
  smaller hc _ Z r χ := residual (s.successor u) _ m.F b hc Z r χ
  pairing := step _ _
  all := selected _ _

/-- The marked-cycle computation, the incoming determinant bit and
the analytic comparison use a single row of the same program. -/
theorem marked (hp : Predecessor A) :
    (pickedTheta m).Characters p ∧
    p.cycle = outputMap p.after
      (liftMap p.kind p.sign (Analysis.SectionTen.source p.tail.cycle p.before)) ∧
    p.cycle ≠ 0 ∧ ∃ b : Witness X, OnFamily m b := by
  obtain ⟨b,hb⟩ := m.principal (FamilyBounds.margins s u hd m.F hp).2
  have h := p.lifted s u hd
  exact ⟨make_characters s u hd m.F m.last X m.tests m.same m.d,
    h.1,h.2,b,onFamily m hb⟩

end BMSZ.Theory.GoodAbsolute
