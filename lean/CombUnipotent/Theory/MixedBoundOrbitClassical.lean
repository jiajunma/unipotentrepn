import CombUnipotent.Theory.MixedBoundOrbitClosure

/-! # Two ordinary geometric inputs, including the special-orbit distinction -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open ClassicalSpace.PolarOrbit.Infinitesimal
open MvPolynomial

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (v : Realization S.toClassicalGroup S.dirs) (u : OrbitFrame S)
  (P : Central.Parameters D S) (Y : Smooth S) (L : Layers S.V Y.E)


def specialSet {V : Type} [AddCommGroup V] [Module ℂ V]
    (C : ClassicalSpace V) (x : End ℂ V) := {y | SpecialOrbit C x y}

/-- The dimension formula on nilpotent orbits alone, independently
of the primitive ideal or representation. -/
structure OrbitBounds (S : Stage) : Prop where
  lower : ∀ x ∈ S.space.g, ∀ ys, HasColumns x ys →
    ∃ k, projects (specialSet S.space x) k ∧ dimension S ys ≤ 2 * (k:ℤ)
  upper : ∀ x ∈ S.space.g, ∀ ys, HasColumns x ys →
    ∀ k, projects (fullSet S.space x) k → 2 * (k:ℤ) ≤ dimension S ys

/-- Only one special orbit of the given shape has to lie in the
maximal-ideal variety, even when the full orbit splits into two. -/
def ContainsDual : Prop :=
  ∃ x ∈ S.space.g, HasColumns x u.orbit ∧ specialSet S.space x ⊆ variety v P.left

/-- One direction of the associated variety theorem, allowing the
full complex isometry group to saturate the compact-finite support. -/
def Saturated : Prop :=
  inClosure (variety v (Annihilator.ideal Y.d))
    (complexSaturation S.space (Weak.matrices (A := S.toClassicalGroup) L))

theorem maximal_lower (h : OrbitBounds S) (hb : ContainsDual v u P) :
    MaximalDimension v u P := by
  obtain ⟨x,hx,hc,ht⟩ := hb
  obtain ⟨k,⟨a,ha⟩,hd⟩ := h.lower x hx _ hc
  have he := projection_bound v P.left k ⟨a,fun p hp ↦ ha p fun y hy ↦ hp y (ht hy)⟩
  unfold MaximalDimension
  omega

end BMSZ.Theory.MixedBound
