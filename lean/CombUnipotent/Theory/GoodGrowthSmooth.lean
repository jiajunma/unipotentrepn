import CombUnipotent.Theory.GoodGrowthSeries
import CombUnipotent.Theory.GoodDirectionsCatalog
import CombUnipotent.Analysis.IntegralCycleFamilyDualSobolev

/-! # The smooth finite central character representations used by the Sobolev input -/

noncomputable section

namespace BMSZ.Theory.GoodGrowth
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open Analysis.QuotientDual Analysis.Symplectic.RadialGrowth
open Topology

open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell.Compact

variable {S : Stage} {xs : DualPart} {p : Paint xs} {X : Smooth S}

/-- A continuous derivative operator on each one-parameter subgroup.
The formula at arbitrary time can be iterated in any order. -/
def Operators (X : Smooth S) : Prop :=
  ∀ d : ℝ → S.G, Direction d → ∃ T : X.E →L[ℂ] X.E,
    ∀ x (L : X.E →L[ℂ] ℂ) (s : ℝ), HasDerivAt (fun t ↦ L (X.π (d t) x))
      (L (X.π (d s) (T x))) s

theorem operators (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
    (he : Bar.Exponentials S) : Operators X := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.E := hc
  intro d hd
  obtain ⟨r,rfl⟩ := he d hd
  exact ⟨⟨X.d r,GoodDifferential.generator X.compat r⟩,Bar.derivative X r⟩

/-- The category for the compact Sobolev topology theorem. It makes
no reference to any theta lift, integral, orbit or cycle prediction. -/
structure Regular (X : Smooth S) : Prop where
  nonzero : Nontrivial X.E
  simple : Analysis.Positive.Irreducible (fun g ↦ (X.π g).toLinearMap)
  complete : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _)
  smooth : Operators X
  growth : Moderate X
  central : Infinitesimal X.d S.center.incl (S.center.character S.rows)

theorem regular (h : Series p X) (he : Bar.Exponentials S) : Regular X := by
  have r := h.theorem_10_9.1
  exact ⟨r.nonzero,r.simple,r.complete,operators r.complete he,series h,r.central⟩

/-- The Harish-Chandra Sobolev theorem is the one remaining topology
input at the given real form. -/
def CompactTopology (A : Stage) : Prop :=
  ∀ X : Smooth A, Regular X → ∀ w : Witness X, Bar.Sobolev w

theorem sobolev (h : Series p X) (he : Bar.Exponentials S)
    (hc : CompactTopology S) : ∃ w : Witness X, Bar.Sobolev w := by
  obtain ⟨w⟩ := h.theorem_10_9.1.unitary
  exact ⟨w,hc X (regular h he) w⟩

end BMSZ.Theory.GoodGrowth
