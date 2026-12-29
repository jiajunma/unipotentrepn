import CombUnipotent.AC.SkewAction
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Annihilator.Simple

/-! # Finite translates and component reduction for simple differentiated quotients -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

open Symbols

variable [FiniteDimensional ℂ V]

/-- First part of Issue 189. This concerns all two-sided ideals. -/
def FiniteConjugates (Q : ClassicalSpace V) : Prop :=
  ∀ J : TwoSidedIdeal (algebra Q), (Set.range fun g : Q.isometryGroup ↦
    Isometry.translate g J).Finite

/-- Second part of Issue 189. No cover action on the differentiated
quotient is supplied or required. -/
def QuotientVarieties (s : Cover G Q) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), M.Irreducible →
    Nonempty (AV.SimpleImage M.fibre) ∧
    ∀ e : AV.SimpleImage M.fibre,
      (Set.range fun k ↦ Isometry.translate (Isometry.image s k) e.Q.ann).Finite ∧
      M.fibre.ann = (⨅ k, Isometry.translate (Isometry.image s k) e.Q.ann) ∧
      (AV.enveloping (matrixLie Q)).av M.fibre =
        ⋃ k, Isometry.dual (Isometry.image s k) '' (AV.enveloping (matrixLie Q)).av e.Q

end BMSZ.AC
