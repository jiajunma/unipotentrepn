import CombUnipotent.AC.PacketForms
import CombUnipotent.AC.PacketReflexive
import CombUnipotent.AC.PacketSymmetric
import CombUnipotent.AC.PacketTransitive

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open scoped ComplexConjugate
open Orbit Counting Quaternionic

variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {M N : Pair s}

/-- Equality in the packet quotient gives an actual intertwiner. -/
theorem class_exact (hm : Member I χ M) (hn : Member I χ N) (h : toClass I χ M hm = toClass I χ N hn) : Same M N := by
  let p : PacketClass I χ s → Prop :=
    Quot.lift (fun X : {P : Pair s // Member I χ P} => Same M X.val)
      (fun a b hab =>
        propext ⟨fun k => same_trans k hab,
          fun k => same_trans k (same_symm hab)⟩)
  have hp : p (toClass I χ M hm) := same_refl
  rw [h] at hp
  exact hp

end BMSZ.AC.PacketDescent
