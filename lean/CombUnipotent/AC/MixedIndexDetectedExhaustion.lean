import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexSeparated
import CombUnipotent.AC.MixedIndexFiniteExhaustion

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

/-- The simple quotients already exhaust all simple classes by the independent upper bound. -/
theorem mixed_detected_exhaustion [Finite L] (F : L → Pair s) (R : Pair s → Ω → ℕ) (π : Ω → L)
    (hm : ∀ i, Member I χ (F i))
    (hp : ∀ M : Pair s, Member I χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : Pair s, Member I χ M → Member I χ N → Same M N → ∀ x, R M x = R N x)
    (hb : ∀ i x, R (F i) x ≤ if π x = i then 1 else 0)
    (h : ListBound I χ s (Nat.card L)) (M : Pair s) (hM : Member I χ M) :
    ∃! i, Same (F i) M := by
  exact mixed_finite_exhaustion F hm (mixed_separated F R π hm hp he hb) h M hM

end BMSZ.AC.PacketDescent
