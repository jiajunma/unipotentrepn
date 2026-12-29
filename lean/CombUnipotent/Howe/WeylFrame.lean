import CombUnipotent.Howe.WeylActualLifts
import CombUnipotent.Howe.History

/-!
# Both operators on a real row frame

Return to the chosen family, including cases where the definition
of Theta asks only for the metaplectic normalization. Its construction
actually supplies both fixed vacuum lines. Uniqueness of compatible
actions then identifies the two frame operators.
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

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Theory.GoodOscillator Theory.GoodIntegral.Generation FamilyBounds
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {S A : ClassicalGroup}
open Orbit.MYD _root_.ACResult Orbit.Levi
open Counting.Continuation BMSZ.Theory.Annihilator
open BMSZ.Howe BMSZ.Howe.CenterImage
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance] GoodOscillator.separates

open CenterTransfer
variable {U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}

theorem placed_lines (F : ClassicalGroup.Family A U R s xs q)
    (k : Cases s xs) (e : F.S k = S) :
    ∃ (m : S.CoverData) (n : A.CoverData),
      Two.Normalized (place F k e).Ω m.standard.line n.standard.line := by
  subst S
  let m := F.phase k
  exact ⟨m.middle,m.source,m.first.normalized m.middle.standard m.source.standard
    (.inl (F.d k).src)⟩

section
variable {S A : Stage} {x : ℕ} {X : Smooth A} {T : Theta S X x}
  (r : RowFrame T) (v : ModelAt S) (v' : ModelAt A)

theorem frame_images
    (hn : ∃ (m : S.toClassicalGroup.CoverData) (n : A.toClassicalGroup.CoverData),
      Two.Normalized T.Ω m.standard.line n.standard.line) :
    (realInvariants v).map r.w = r.w.range ⊓ r.w'.range ∧
    (realInvariants v').map r.w' = r.w.range ⊓ r.w'.range := by
  obtain ⟨m,n,h⟩ := hn
  let P : SchrödingerPair S.toClassicalGroup A.toClassicalGroup :=
    ⟨m,n,T.descent.dual,T.l,T.Ω,T.pair,h⟩
  have he : r.w = v.action (weak_left P) := r.left.unique (v.compatible (weak_left P) S.add)
  have he' : r.w' = v'.action (weak_right P) :=
    r.right.unique (v'.compatible (weak_right P) A.add)
  rw [he,he']
  exact real_intersection v v' P

theorem frame_lifts
    (hn : ∃ (m : S.toClassicalGroup.CoverData) (n : A.toClassicalGroup.CoverData),
      Two.Normalized T.Ω m.standard.line n.standard.line)
    (h : Set.range S.center.incl = (realInvariants v : Set S.R))
    (h' : Set.range A.center.incl = (realInvariants v' : Set A.R)) :
    Lifts S.center A.center r.w r.w' ∧ Lifts A.center S.center r.w' r.w := by
  obtain ⟨hl,hr⟩ := frame_images r v v' hn
  exact ⟨lifts_of_images v v' _ _ h h' (hl.trans hr.symm),
    lifts_of_images v' v _ _ h' h (hr.trans hl.symm)⟩

end

end BMSZ.Theory.Paper.Howe
