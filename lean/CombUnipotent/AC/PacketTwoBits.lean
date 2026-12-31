import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketBitUpper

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

variable {A : Type} [Finite A] {a b : ℤ}

/-- An actual pair of determinant coordinates bounds the fibre cardinality. -/
theorem two_bit_bound (x y : A → Bool) (hx : ∀ i, (x i).toNat < choices a) (hy : ∀ i, (y i).toNat < choices b) (h : ∀ i j, x i = x j → y i = y j → i = j) : Nat.card A ≤ choices a * choices b := by
  classical
  have hb : ∀ u v : Bool, u.toNat = v.toNat → u = v := by
    intro u v huv
    cases u <;> cases v <;> simp_all
  apply bit_card_le (fun i => ⟨(x i).toNat, hx i⟩)
    (fun i => ⟨(y i).toNat, hy i⟩)
  intro i j hxi hyi
  apply h i j
  · exact hb _ _ (congrArg Fin.val hxi)
  · exact hb _ _ (congrArg Fin.val hyi)

end BMSZ.AC.PacketDescent
