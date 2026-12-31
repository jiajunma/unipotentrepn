import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketLabelBound
import CombUnipotent.AC.PacketFiniteInjection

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

/-- The pointwise descent data imply the inequality on all separated simple pairs. -/
theorem orthogonal_packet_inequality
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
        {i : Labels xs k z // g i = some t})) :
    ListBound I χ s (Nat.card (Labels xs k z)) := by
  apply list_bound_of_label_injections
  intro n X hX hsep
  obtain ⟨e, -⟩ := orthogonal_label_bound X hsep p q m j r u v ht
    (fun i => f ⟨X i, hX i⟩) (fun i => x ⟨X i, hX i⟩) (fun i => y ⟨X i, hX i⟩)
    (fun i => s₁ ⟨X i, hX i⟩) (fun i => s₂ ⟨X i, hX i⟩)
    (fun i => d₁ ⟨X i, hX i⟩) (fun i => d₂ ⟨X i, hX i⟩)
    (fun i k h1 h2 h3 => hg ⟨X i, hX i⟩ ⟨X k, hX k⟩ h1 h2 h3)
    (fun i => hx ⟨X i, hX i⟩)
    (fun i => hy ⟨X i, hX i⟩)
    g hc
  exact ⟨e⟩

end BMSZ.AC.PacketDescent
