import CombUnipotent.Theory.NormalizedComparison
import CombUnipotent.Theory.GoodParameterPosition
import CombUnipotent.Analysis.IntegralFockFrameCriterion
import CombUnipotent.Analysis.IntegralFockDoublePair

/-! # The normalized oscillator for a pair does not depend on the adapted frame -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis (Kind Model)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Module

namespace OscillatorChoice

attribute [local instance] ClassicalGroup.locally

variable {S A U R : ClassicalGroup}

theorem exists_standard (s : S.CoverData) (a : A.CoverData)
    (h : Two.Fock.Matching S.sig A.sig) : Nonempty (Standard S A) := by
  obtain ⟨l,P,⟨d⟩,e⟩ := s.oscillator a h
  exact ⟨⟨l,P,d,s,a,e⟩⟩

variable {s : Kind} {xs : DualPart} {q : Signs} (F : A.Family U R s xs q) (k : Cases s xs)

/-- The oscillator in the doubling construction is normalized on both factors
even when neither factor is metaplectic. -/
def selected (e : F.S k = S) : Standard S A := by
  subst S
  exact ⟨F.l k,(F.d k).first,(F.d k).D,(F.phase k).middle,(F.phase k).source,
    (F.phase k).first.normalized (F.phase k).middle.standard (F.phase k).source.standard
      (.inl (F.d k).src)⟩

theorem place_eq (e : F.S k = S) :
    ∃ T : Model (place F k e).l ≃L[ℂ] Model (selected F k e).l,
      ∀ g x, T (((place F k e).Ω.atPoint g).op x) =
        ((selected F k e).Ω.atPoint g).op (T x) := by
  subst S
  exact ⟨ContinuousLinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩

end OscillatorChoice

end BMSZ.Theory.GoodIntegral
