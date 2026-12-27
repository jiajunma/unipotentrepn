import CombUnipotent.Analysis.IntegralTenSuccessive

/-! # The recursive representation of (3.16) on its actual vector space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {S A : Stage} {x : ℕ}
variable {X : Smooth A}

/-- The oscillator and twists on a single step, with their infinitesimal
actions. Signs are specified separately by the combinatorial parameter. -/
structure Theta (S : Stage) {A : Stage} (X : Smooth A) (x : ℕ) where
  descent : Successor S A x
  before : UnitaryCharacter A.G
  after : UnitaryCharacter S.G
  before_sq : ∀ g, before.val g * before.val g = 1
  after_sq : ∀ g, after.val g * after.val g = 1
  before_mp : A.sig.kind = .M → before.val = 1
  after_mp : S.sig.kind = .M → after.val = 1
  l : ℕ
  Ω : Oscillator (S.G × A.G) l
  pair : DualPair S.native.defining A.native.defining Ω
  normalized : S.sig.kind = .M →
    ∃ L : Symplectic.Two.CompactLine S.native.defining,
    ∃ N : Symplectic.Two.CompactLine A.native.defining, Symplectic.Two.Normalized Ω L N
  d : S.R →ₐ[ℂ] Module.End ℂ (LiftSpace Ω (before.twist X.π))
  compat : Compatible S.dirs (full Ω (before.twist X.π)) d

namespace Theta

variable (T : Theta S X x)

abbrev input := T.before.twist X.π
abbrev space := LiftSpace T.Ω T.input
abbrev output := lift T.Ω T.input T.after

theorem separated : T2Space T.space := by
  have : IsClosed (differences T.Ω T.input : Set (CompletedTensor X.E (Model T.l))) :=
    relations_closed _
  exact inferInstanceAs (T2Space (CompletedTensor X.E (Model T.l) ⧸ differences T.Ω T.input))

def rep : Smooth S where
  E := T.space
  poly := polynormable_quotient (differences T.Ω T.input)
  count := first_quotient (differences T.Ω T.input)
  sep := T.separated
  π := T.output
  strong := fun x ↦ T.after.cont.smul (full_strong T.input T.Ω continuous_id x)
  d := T.d
  compat := T.compat.twist T.after T.after_sq S.add

theorem genuine : Genuine S.native.defining T.output := by
  intro hs
  obtain ⟨_,_,hn⟩ := T.normalized hs
  exact genuine_full T.pair hn T.descent.dual T.input T.after T.after_mp hs

theorem input_genuine (h : Genuine A.native.defining X.π) :
    Genuine A.native.defining T.input := by
  intro ha g he hn u
  change T.before.val g • X.π g u = _
  rw [T.before_mp ha,MonoidHom.one_apply,one_smul,h ha g he hn]

theorem input_simple (h : Positive.Irreducible (fun g ↦ (X.π g).toLinearMap)) :
    Positive.Irreducible (fun g ↦ (T.input g).toLinearMap) := by
  intro M hc hm
  let m : Invariant T.input := ⟨M,hc,hm⟩
  exact h M hc ((untwist T.before) m).prop.2

end Theta

end InductionStep

end BMSZ.Analysis.SectionTen
