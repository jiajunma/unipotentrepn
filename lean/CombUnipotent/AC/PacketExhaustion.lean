import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}
variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}
  (f : Labels xs k z → Pair s)

/-- The fixed-signature finite-list bound exhausts the full simple pair classes. -/
theorem good_packet_exhaustion
    (hm : ∀ i, Member I χ (f i))
    (hf : ∀ i j, Same (f i) (f j) → i = j)
    (h : ListBound I χ s (Nat.card (Labels xs k z)))
    (M : Pair s) (hM : Member I χ M) :
    ∃! i, Same (f i) M := by
  classical
  have hex : ∃ i, Same (f i) M := by
    by_contra hnone
    have hnone' : ∀ i, ¬ Same (f i) M := fun i hi => hnone ⟨i, hi⟩
    let g : Option (Labels xs k z) → Pair s := fun i => i.elim M f
    have hgm : ∀ i, Member I χ (g i) := by
      intro i
      cases i with
      | none => exact hM
      | some i => exact hm i
    have hgf : ∀ i j : Option (Labels xs k z), Same (g i) (g j) → i = j := by
      intro i j hij
      exact adjoin_separated hf M hnone' i j hij
    have hle := finite_family_bound (f := g) h hgm hgf
    have hcard : Nat.card (Option (Labels xs k z)) = Nat.card (Labels xs k z) + 1 := by
      letI : Fintype (Labels xs k z) := Fintype.ofFinite (Labels xs k z)
      simp only [Nat.card_eq_fintype_card, Fintype.card_option]
    omega
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, hi, fun j hj => label_unique hf hj hi⟩

end BMSZ.AC.PacketDescent
