import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical ComplexConjugate
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {χ : G → ℂ} {L Ω : Type}

/-- Any separated family attaining the list bound exhausts the full packet. -/
theorem mixed_finite_exhaustion [Finite L] (F : L → Pair s)
    (hm : ∀ i, Member I χ (F i))
    (hf : ∀ i j, Same (F i) (F j) → i = j)
    (h : ListBound I χ s (Nat.card L))
    (M : Pair s) (hM : Member I χ M) : ∃! i, Same (F i) M := by
  classical
  letI := Fintype.ofFinite L
  have hex : ∃ i, Same (F i) M := by
    by_contra hn
    have hn' : ∀ i, ¬ Same (F i) M := fun i hi => hn ⟨i, hi⟩
    let g : Option L → Pair s := fun o => o.elim M F
    have hgm : ∀ o, Member I χ (g o) := by
      intro o
      cases o with
      | none => exact hM
      | some i => exact hm i
    have hgf : ∀ a b : Option L, Same (g a) (g b) → a = b :=
      adjoin_separated (f := F) hf M hn'
    have hb : Nat.card (Option L) ≤ Nat.card L :=
      finite_family_bound (f := g) h hgm hgf
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option] at hb
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact label_unique (f := F) hf hj hi

end BMSZ.AC.PacketDescent
