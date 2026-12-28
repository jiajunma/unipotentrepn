import CombUnipotent.Theory.MixedBoundGeometryRanks

/-! # One-sided dimension inputs for infinitesimal characters and associated varieties -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module

variable {S : Stage} (u : OrbitFrame S)


variable {D : LocalData} [LocalAssumptions D] (P : Central.Parameters D S)
  (X : Smooth S) (F : Layers S.V X.E)

/-- One direction of the maximal-ideal orbit formula, for one extension only.
There is no representation in this input. -/
def Lower : Prop :=
  ∀ d : ℕ, Growth P.left d → dimension S u.orbit ≤ 2 * (d:ℤ)

/-- The upper estimate on the annihilator quotient afforded by a point
of the associated variety. No prescribed orbit or ideal occurs here. -/
def Upper : Prop :=
  ∃ x ∈ Weak.matrices (A := S.toClassicalGroup) F, ∃ n : ℕ,
    Growth (Annihilator.ideal X.d) n ∧ ∀ ys, HasColumns x ys → 2 * (n:ℤ) ≤ dimension S ys

/-- The geometric inputs on the given row. Only the upper estimate
is asked on representations, before imposing any rank bound. -/
structure Estimates : Prop where
  noetherian : IsNoetherianRing S.R
  lower : Lower u P
  upper : ∀ Y : Smooth S, @CompleteSpace Y.E (IsTopologicalAddGroup.rightUniformSpace _) →
    Genuine S.native.defining Y.π → Nontrivial Y.E →
    Analysis.Positive.Irreducible (fun g ↦ (Y.π g).toLinearMap) →
    Infinitesimal Y.d S.center.incl (S.center.character S.rows) →
    ∀ L : Layers S.V Y.E, Layers.Good u.P S.native.K.subtype Y.π L → Upper Y L

end BMSZ.Theory.MixedBound
