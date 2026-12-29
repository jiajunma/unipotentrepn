import CombUnipotent.AC.HCInduced
import CombUnipotent.AC.PBWPower

/-! # Each induced graded module inherits the same annihilation exponent -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

variable [FiniteDimensional ℂ V] {xs : DualPart} {F : Layers V Y}

theorem Sequence.powers (e : Sequence M N R) (ha : ∀ u, F.act u = N.D (direction Q u))
    (I : Ideal (Poly V)) {n : ℕ} (h : power F.Gr I n = ⊥) :
    power (e.pull ha).Gr I n = ⊥ ∧ power (e.push ha).Gr I n = ⊥ := by
  have hj : Function.Injective (e.pull_maps ha).induced :=
    inverse_injective F e.j _ e.inj (e.left_acts ha)
  have hq : Function.Surjective (e.push_maps ha).induced :=
    F.onto_image e.p _ (e.right_acts ha)
  have hi := power_iff.mp h
  exact ⟨power_iff.mpr (hi.trans (annihilator_inj _ hj)),
    power_iff.mpr (hi.trans (annihilator_surj _ hq))⟩

end BMSZ.AC.HC
