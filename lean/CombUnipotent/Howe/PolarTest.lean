import CombUnipotent.Howe.PolarTwist
import CombUnipotent.Howe.IterateAll

/-!
# Compact character test for the printed recursion

Only the initial character and the compact restrictions of the
oscillator characters and the two row twists enter this test.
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


variable (P : Choices) {xs : DualPart} {x : ℕ}

def rowPhase : {ys : DualPart} → (p : Paint ys) → (groupAt p.kind p.sign).native.K → ℂ
  | [],p => fun k ↦ (first p).val k.val
  | _ :: _,p => fun k ↦ (post p).val k.val * (P (row_pair p)).targetCharacter k

def changeKind {a b : Kind} {s} (e : a = b)
    (χ : (groupAt a s).native.K → ℂ) : (groupAt b s).native.K → ℂ :=
  e ▸ χ

def priorPhase (p : Paint (x :: xs)) : (SourceGroup p).native.K → ℂ :=
  changeKind p.dual (rowPhase P p.tail)

def inputPhase (p : Paint (x :: xs)) (k : (SourceGroup p).native.K) : ℂ :=
  (pre p).val k.val * priorPhase P p k

def Aligned : {ys : DualPart} → Paint ys → Prop
  | [],_ => True
  | _ :: _,p => Aligned p.tail ∧ MatchesVacuum (P (row_pair p)) (inputPhase P p)

theorem rowPhase_ne (p : Paint xs) (k : (groupAt p.kind p.sign).native.K) :
    rowPhase P p k ≠ 0 := by
  cases xs with
  | nil => exact character_ne_zero (first p).val k.val
  | cons z zs =>
    exact mul_ne_zero (character_ne_zero (post p).val k.val)
      (character_ne_zero (P (row_pair p)).targetCharacter k)

theorem prior_polar (p : Paint (x :: xs))
    (h : HasPolar (cover p.tail.kind p.tail.sign) (integralRep p.tail) (rowPhase P p.tail)) :
    HasPolar (cover p.kind.dual p.tail.sign) (integralPrior p) (priorPhase P p) := by
  have transfer (s : Kind) (e : p.tail.kind = s) :
      HasPolar (cover s p.tail.sign)
        ((tower standard).rep s p.tail.sign (integralRow p.tail))
        (changeKind e (rowPhase P p.tail)) := by
    subst s
    exact h
  exact transfer _ p.dual

end BMSZ.Howe.SmoothTower
