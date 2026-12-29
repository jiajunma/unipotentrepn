import CombUnipotent.Howe.PolarStart

/-!
# Two consecutive rows with the same compact exponent

Both phases are computed on one and the same cover. In particular a
half integral character at a metaplectic row is compared on the cover
itself, before cancellation.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate

open Symplectic.Two

variable (P : Choices) {x y : ℕ} {xs : DualPart} (p : Paint (x :: y :: xs))

def adjacentSign : (SourceGroup p).native.K → ℂ :=
  changeKind p.dual (fun k ↦ (post p.tail).val k.val)

def AdjacentSigns : Prop :=
  ∀ k : (SourceGroup p).native.K, (pre p).val k.val * adjacentSign p k = 1

def EqualExponents : Prop :=
  Sharp.Matches (SourceGroup p).sig (SourceGroup p.tail).sig (TargetGroup p).sig

theorem adjacent_phase (k : (SourceGroup p).native.K) :
    priorPhase P p k = adjacentSign p k * (cover p.kind.dual p.tail.sign).standard.line.value k.val ^
      (-exponent (SourceGroup p).sig.kind (imbalance (SourceGroup p.tail).sig)) := by
  have change (s : Kind) (e : p.tail.kind = s) (u : (groupAt s p.tail.sign).native.K) :
      changeKind e (rowPhase P p.tail) u =
      changeKind e (fun v ↦ (post p.tail).val v.val) u *
        (cover s p.tail.sign).standard.line.value u.val ^
          (-exponent (groupAt s p.tail.sign).sig.kind (imbalance (SourceGroup p.tail).sig)) := by
    subst s
    exact congrArg ((post p.tail).val u.val * ·)
      (compact_target_character (P (row_pair p.tail)) u)
  exact change _ p.dual k

theorem signs_off (a : p.before = false) (b : p.tail.after = false) :
    AdjacentSigns p := by
  have change (s : Kind) (e : p.tail.kind = s) (u : (groupAt s p.tail.sign).native.K) :
      changeKind e (fun v ↦ (post p.tail).val v.val) u = 1 := by
    subst s
    rw [post_off _ b]
    rfl
  intro k
  rw [adjacentSign,change,pre_off _ a]
  exact one_mul _

theorem matched_exponents (e : EqualExponents p) :
    MatchesVacuum (P (row_pair p)) (inputPhase P p) ↔ AdjacentSigns p := by
  have f (k : (SourceGroup p).native.K) :
      inputPhase P p k * (P (row_pair p)).sourceCharacter k =
        (pre p).val k.val * adjacentSign p k := by
    have hn := (cover p.kind.dual p.tail.sign).standard.line.ne k.prop
    unfold EqualExponents Sharp.Matches at e
    rw [inputPhase,adjacent_phase,compact_source_character,e,zpow_neg]
    have hn' := zpow_ne_zero
      (exponent (SourceGroup p).sig.kind (imbalance (TargetGroup p).sig)) hn
    rw [mul_assoc,mul_assoc,inv_mul_cancel₀ hn',mul_one]
  exact forall_congr' fun k ↦ by rw [f]

theorem aligned_adjacent (e : EqualExponents p) :
    Aligned P p ↔ Aligned P p.tail ∧ AdjacentSigns p := by
  rw [Aligned,matched_exponents P p e]

theorem aligned_next (a : p.before = false) (b : p.tail.after = false)
    (e : EqualExponents p) (h : Aligned P p.tail) : Aligned P p :=
  (aligned_adjacent P p e).mpr ⟨h,signs_off p a b⟩

end BMSZ.Howe.SmoothTower
