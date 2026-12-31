import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketListBound
import CombUnipotent.AC.PacketCard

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

variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}
variable {T : Type} [Finite T]
variable {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ}

/-- The cardinality formula from rank data and reconstruction retains both determinant sectors. -/
theorem orthogonal_packet_card
    (p q m : ℤ) (j : T → ℕ) (r : T → Bool) (u v : T → ℤ)
    (ht : ∀ t, (p - 2 * m + v t) + (q - 2 * m + u t) = 2 * ((j t : ℤ) + 1))
    (f : {M : Pair s // Member I χ M} → T) (x y : {M : Pair s // Member I χ M} → Bool) (s₁ s₂ d₁ d₂ : {M : Pair s // Member I χ M} → ℤ)
    (hg : ∀ i k, f i = f k → x i = x k → y i = y k → Same i.val k.val)
    (hx : ∀ i, 0 ≤ p - 2 * m + s₁ i ∧ s₁ i ≤ v (f i) ∧
      (s₁ i = v (f i) → p - 2 * m + s₁ i = 0 → d₁ i = s₁ i) ∧
      (p - 2 * m + d₁ i = 0 → x i = false))
    (hy : ∀ i, 0 ≤ q - 2 * m + s₂ i ∧ s₂ i ≤ u (f i) - (if r (f i) then 1 else 0) ∧
      (s₂ i = u (f i) - (if r (f i) then 1 else 0) → q - 2 * m + s₂ i = 0 → d₂ i = s₂ i) ∧
      (q - 2 * m + d₂ i = 0 → y i = false))
    (g : Labels xs k z → Option T)
    (hc : ∀ t, 0 ≤ p - 2 * m + v t → 0 ≤ q - 2 * m + u t →
      Nonempty ((Tails (j t) (r t)
        ((p - 2 * m + v t).toNat, (q - 2 * m + u t).toNat) × Bool) ↪
        {i : Labels xs k z // g i = some t}))
    (F : Labels xs k z → Pair s)
    (hm : ∀ i, Member I χ (F i))
    (hf : ∀ i j, Same (F i) (F j) → i = j)
    (ho : OrbitInput xs (root k)) :
    Nat.card (PacketClass I χ s) = twists xs k * goodCount xs k z := by
  exact good_packet_card F hm hf (orthogonal_packet_inequality p q m j r u v ht f x y s₁ s₂ d₁ d₂ hg hx hy g hc) ho

end BMSZ.AC.PacketDescent
