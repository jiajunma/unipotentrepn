import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open Orbit Counting Quaternionic SignatureCounts

variable {T A B : Type} [Finite T] [Finite A] [Finite B]

/-- Separating members by the transverse label and bits separates each fibre. -/
theorem bits_separate_fibre (f : A → T) (x y : A → Bool)
    (h : ∀ i j, f i = f j → x i = x j → y i = y j → i = j) (t : T) :
    ∀ i j : {i : A // f i = t}, x i.val = x j.val → y i.val = y j.val → i = j := by
  intro i j hx hy
  apply Subtype.ext
  exact h i.val j.val (i.property.trans j.property.symm) hx hy

end BMSZ.AC.PacketDescent
