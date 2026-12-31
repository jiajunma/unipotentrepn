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

/-- A GD1 comparison and separation of the source list determine its indices. -/
theorem index_separation_of_gd {n : ℕ} (X : Fin n → Pair s) (f : Fin n → T)
    (x y : Fin n → Bool) (h : ∀ i j, Same (X i) (X j) → i = j)
    (hg : ∀ i j, f i = f j → x i = x j → y i = y j → Same (X i) (X j)) :
    ∀ i j, f i = f j → x i = x j → y i = y j → i = j := by
  intro i j hf hx hy
  exact h i j (hg i j hf hx hy)

end BMSZ.AC.PacketDescent
