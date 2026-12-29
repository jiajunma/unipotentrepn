import CombUnipotent.Howe.CenterStep

/-!
# Invariant centers along successive deletions

The group of a deleted row is indexed by the dual kind.
Express the previous center and its triangular realization on
that group by transport along the equality of kinds. The only
operator hypotheses are one containment and joint tests at each
edge of this particular painting.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open GoodOscillator BMSZ.Howe.CenterTransfer
variable {ys : DualPart} {Z : Type} (p : Paint ys) {s : Kind} (e : p.kind = s)
  {z : centerAt (atCover p) Z}

def centerOn (p : Paint ys) {s : Kind} (e : p.kind = s) (z : centerAt (atCover p) Z) :
    centerAt (cover s p.sign) Z := by
  subst s
  exact z

def harishOn (h : (nativeModel (atCover p)).HarishChandra z) :
    (nativeModel (cover s p.sign)).HarishChandra (centerOn p e z) := by
  subst s
  exact h

theorem prior_inf (P : Choices) (a : CasselmanWallach (cover s p.sign)
    (operators ((tower P).rep s p.sign (row P p)))) :
    Infinitesimal (actionDiff _ a) (centerOn p e z).incl ((centerOn p e z).character ys) ↔
    Infinitesimal (rowDiff P p) z.incl (z.character ys) := by
  subst s
  rfl

def AlongCenters : {xs : DualPart} → (q : Paint xs) → {Y : Type} →
    {y : centerAt (atCover q) Y} → (nativeModel (atCover q)).HarishChandra y → Prop
  | [],_,_,_,_ => True
  | _ :: _,q,_,y,h =>
    ∃ (U : Type) (u : centerAt (atCover q.tail) U)
      (a : (nativeModel (atCover q.tail)).HarishChandra u)
      (Q : SchrödingerPair (TargetGroup q) (SourceGroup q)),
      AlongCenters q.tail a ∧
      Tests h (harishOn q.tail q.dual a)
        (targetDiff Q (atCover q)) (sourceDiff Q (beforeCover q)) ∧
      Lifts y (centerOn q.tail q.dual u) (targetDiff Q (atCover q)) (sourceDiff Q (beforeCover q))

theorem history_character (P : Choices) (h : (nativeModel (atCover p)).HarishChandra z)
    (a : AlongCenters p h) :
    Infinitesimal (rowDiff P p) z.incl (z.character ys) := by
  induction ys generalizing Z with
  | nil => exact seed_character P p h
  | cons x xs ih =>
    rw [AlongCenters] at a
    obtain ⟨U,u,h',Q,b,t,l⟩ := a
    exact spectral_step p P Q h (harishOn p.tail p.dual h') t l
      ((prior_inf p.tail p.dual P (tail_smooth P p)).mpr (ih p.tail h' b))

end BMSZ.Theory.Paper.Howe
