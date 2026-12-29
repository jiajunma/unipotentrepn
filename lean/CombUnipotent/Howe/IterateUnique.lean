import CombUnipotent.Howe.IterateTransport

/-!
# Uniqueness of the iterated integral label

Changes of smooth duals, Haar measures and normalized models may
be made independently at each level. An equivalent representative
of the preceding label may be used as well.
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

variable {xs : DualPart} {x : ℕ}

theorem integral_step_match (p : Paint (x :: xs))
    {Q R : SchrödingerPair (TargetGroup p) (SourceGroup p)}
    {X Z : Action (SourceGroup p).G} {m n : Measure (SourceGroup p).G}
    [m.IsHaarMeasure] [n.IsHaarMeasure]
    (D : StepData p Q X m) (F : StepData p R Z n) (a : Action.Match X Z) :
    Nonempty (Action.Match (afterIntegral p D) (afterIntegral p F)) := by
  obtain ⟨e⟩ := D.equivalent F (match_twist (pre p).val a)
  exact ⟨match_twist (post p).val e⟩

theorem Iterates.unique {p : Paint xs} {i j : Index} (a : Iterates p i) (b : Iterates p j) :
    i = j := by
  induction xs generalizing i j with
  | nil => exact ((iterates_start _ _).mp a).trans ((iterates_start _ _).mp b).symm
  | cons y ys ih =>
    obtain ⟨k,hk,_,_,_,D,rfl⟩ := (iterates_step _ _).mp a
    obtain ⟨l,hl,_,_,_,F,rfl⟩ := (iterates_step _ _).mp b
    have h := ih hk hl
    subst l
    obtain ⟨e⟩ := integral_step_match p D F
      (matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl))
    exact congrArg (tag p.kind p.sign) (label_eq e)

theorem integral_unique (p : Paint xs) : ∃! i, Iterates p i := by
  obtain ⟨i,h⟩ := integral_exists p
  exact ⟨i,h,fun _ a ↦ a.unique h⟩

def integralRow (p : Paint xs) := (integral_exists p).choose

theorem integral_iterates (p : Paint xs) : Iterates p (integralRow p) :=
  (integral_exists p).choose_spec

theorem integral_iff (p : Paint xs) (i : Index) : Iterates p i ↔ integralRow p = i :=
  ⟨(integral_iterates p).unique,fun e ↦ e ▸ integral_iterates p⟩

def integralRep (p : Paint xs) := repAt p (integralRow p)

abbrev integralPrior (p : Paint (x :: xs)) := sourceAt p (integralRow p.tail)

theorem integral_start (p : Paint []) : integralRow p = seed p :=
  (iterates_start p _).mp (integral_iterates p)

theorem integral_first (P : Choices) (p : Paint [x]) : integralRow p = row P p :=
  ((integral_iterates p).first P).symm

end BMSZ.Howe.SmoothTower
