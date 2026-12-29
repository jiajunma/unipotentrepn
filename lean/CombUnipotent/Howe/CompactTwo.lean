import CombUnipotent.Howe.CompactStep

/-!
# The compact two-row range

The two-row size test has a single exception at a metaplectic
target with equal rows. This describes the surjective polarization
test, without asserting vanishing in the exceptional range.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {x y : ℕ}

theorem two_sizes {s a t : Signature} (r : ActualMargins.Rows s a t x y [])
    (h : a.rank = 0) :
    (a.p ≤ s.q ∧ a.q ≤ s.p) ↔ (s.kind = .M → y < x) := by
  have u := r.top
  have v := r.once
  have w := r.twice
  have f := a.valid
  have g := s.valid
  have j := r.ordered
  cases e : s.kind <;>
    simp [r.src,r.next,e,Valid,Signature.dim,Signature.rank,Kind.dual,Kind.shift] at u v w f g h ⊢
  case M =>
    have h₁ : s.p + s.q = x + y := by exact_mod_cast u
    have h₂ : a.p + a.q = y + 1 := by exact_mod_cast v
    omega
  case Dstar =>
    have h₁ : s.p + s.q = x + y := by exact_mod_cast u
    have h₂ : a.p + a.q + 1 = y := by
      have : (a.p : ℝ) + a.q + 1 = y := by linarith
      exact_mod_cast this
    omega
  all_goals first | omega | linarith

variable (P : Choices) (p : Paint [x,y]) [CompactSpace (SourceGroup p).G]

theorem fits_two : FitsPolarization p ↔ (p.kind = .M → y < x) := by
  rw [← target_kind p]
  exact two_sizes (successive p) ((SourceGroup p).compact_iff_rank.mp inferInstance)

theorem passes_two_compact (h : p.kind = .M → y < x) : Passes p :=
  passes_compact p (passes_first p.tail) ((fits_two p).mpr h)

theorem compact_two (h : p.kind = .M → y < x) :
    (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (cover p.kind p.sign) (row_rep P p) (order p) ∧ row P p = integralRow p := by
  have t := passes_two_compact p h
  obtain ⟨a,b,c,d⟩ := passes_analytic P p t
  exact ⟨a,b,c,d,(passes_full P p t).2⟩

end BMSZ.Howe.SmoothTower
