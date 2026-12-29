import CombUnipotent.Howe.StepTwo

/-!
# Iterated integral quotients

The recursion starts at the actual initial line. At a successor it
takes an integral quotient using a smooth dual of the preceding
representative. Every choice at every step is allowed. Smoothness,
positivity, the order, nonvanishing and uniqueness of the result
are separate questions.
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

abbrev repAt (p : Paint xs) := (tower standard).rep p.kind p.sign

abbrev sourceAt (p : Paint (x :: xs)) := (tower standard).rep p.kind.dual p.tail.sign

abbrev resultAt (p : Paint (x :: xs)) (Y : Action (TargetGroup p).G) :=
  tag p.kind p.sign (label Y)

def Iterates : {ys : DualPart} → Paint ys → Index → Prop
  | [],p,i => i = seed p
  | _ :: _,p,i => ∃ j, Iterates p.tail j ∧
      ∃ (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
        (m : Measure (SourceGroup p).G) (_hm : m.IsHaarMeasure)
        (D : StepData p Q (sourceAt p j) m), i = resultAt p (afterIntegral p D)

theorem iterates_start (p : Paint []) (i : Index) : Iterates p i ↔ i = seed p := Iff.rfl

theorem iterates_step (p : Paint (x :: xs)) (i : Index) :
    Iterates p i ↔ ∃ j, Iterates p.tail j ∧
      ∃ (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
        (m : Measure (SourceGroup p).G) (_hm : m.IsHaarMeasure)
        (D : StepData p Q (sourceAt p j) m), i = resultAt p (afterIntegral p D) :=
  Iff.rfl

namespace Iterates

theorem extend {p : Paint (x :: xs)} {j : Index} (h : Iterates p.tail j)
    {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
    {m : Measure (SourceGroup p).G} [hm : m.IsHaarMeasure] (D : StepData p Q (sourceAt p j) m) :
    Iterates p (resultAt p (afterIntegral p D)) :=
  (iterates_step p _).mpr ⟨j,h,Q,m,hm,D,rfl⟩

theorem mem (P : Choices) {p : Paint xs} {i : Index} (h : Iterates p i) :
    i ∈ (tower P).cw p.kind p.sign := by
  cases xs with
  | nil =>
    rw [(iterates_start _ _).mp h]
    exact (seed_simple P p).1
  | cons y ys =>
    obtain ⟨_,_,_,_,_,D,rfl⟩ := (iterates_step _ _).mp h
    exact tagged P (step_smooth p D)

theorem smooth {p : Paint xs} {i : Index} (h : Iterates p i) :
    CasselmanWallach (cover p.kind p.sign) (operators (repAt p i)) :=
  (member standard _ (h.mem standard)).1

theorem tag_rep {p : Paint xs} {i : Index} (h : Iterates p i) :
    tag p.kind p.sign (label (repAt p i)) = i :=
  (member standard _ (h.mem standard)).2

end Iterates

end BMSZ.Howe.SmoothTower
