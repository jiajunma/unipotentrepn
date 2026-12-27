import CombUnipotent.Analysis.IntegralTenOrigin

/-! # The character convention of Section 3.4 and the actual first lift -/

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


def Stage.det (S : Stage) (g : S.G) : ℂ :=
  LinearMap.det (S.native.defining.data.rep g).val.toLinearMap

def Stage.negativeDet (S : Stage) (g : S.G) : ℂ :=
  LinearMap.det (Symplectic.OrthogonalSum.negative S.space (S.native.defining.data.rep g))

def Stage.linear (S : Stage) : Prop :=
  S.sig.kind ≠ .M → Function.Injective S.native.cover.proj

/-- At the empty partition the negative odd character is the determinant,
the metaplectic character is genuine, and every other line is trivial. -/
structure Line.Correct (L : Line X) : Prop where
  negative : A.sig.kind = .B → A.sig.p = 0 → ∀ g, L.character.val g = A.det g
  genuine : A.sig.kind = .M → ∀ g, A.native.defining.data.rep g = 1 → g ≠ 1 →
    L.character.val g = -1
  ordinary : A.sig.kind ≠ .M → (A.sig.kind = .B → A.sig.p ≠ 0) →
    ∀ g, L.character.val g = 1

/-- The interpretation of the trivial Lie algebra and the associated
cycle of a one dimensional representation at the origin. -/
structure Origin (S : Stage) where
  cat : Category S
  scalar : ∀ z, S.center.incl z = algebraMap ℂ S.R (S.center.character S.rows z)
  read : ∀ {Y : Smooth S} (L : Line Y), L.Correct →
    S.cycles.has Y.π (originCycle S.sig.kind S.signs)

variable {xs : DualPart} {p : Paint xs}

def Origin.initial (D : Origin A) (a : p.Realizes A) (hn : A.sig.dim ≤ 1)
    (L : Line X) (hc : L.Correct) : Initial X where
  size := hn
  line := L
  sign := hc.genuine
  scalar := D.scalar
  cat := D.cat
  origin := by rw [a.small hn]; exact D.read L hc

theorem Built.seed {p : Paint []} (a : p.Realizes A) (D : Origin A)
    (L : Line X) (hc : L.Correct) : Built p X :=
  .start a (D.initial a (Stage.empty_size a.rows) L hc)

theorem Theta.singleton (T : Theta S X x) (hn : S.sig.dim ≤ 1)
    (hA : A.linear) (hS : S.linear) (L : Line X) :
    ∃ N : Line T.rep, N.Correct := by
  obtain ⟨hk,_,_,_,_⟩ := T.descent.small hn
  have ha : A.sig.kind ≠ .M := by
    rw [T.descent.dual]
    rcases hk with h|h <;> simp [h,Kind.dual]
  have hs : S.sig.kind ≠ .M := by rcases hk with h|h <;> simp [h]
  have hb : S.sig.kind ≠ .B := by rcases hk with h|h <;> simp [h]
  obtain ⟨N,hN⟩ := T.zero_line hn (hA ha) (hS hs) L
  exact ⟨N,fun h ↦ (hb h).elim,fun h ↦ (hs h).elim,fun _ _ _ ↦ by rw [hN]; rfl⟩

end InductionStep

end BMSZ.Analysis.SectionTen
