import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexPointIndex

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

/-- Quotients with detected ranks in distinct fibres cannot be isomorphic. -/
theorem mixed_separated
    (F : L → Pair s) (R : Pair s → Ω → ℕ) (π : Ω → L)
    (hm : ∀ i, Member I χ (F i))
    (hp : ∀ M : Pair s, Member I χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : Pair s, Member I χ M → Member I χ N → Same M N → ∀ x, R M x = R N x)
    (hb : ∀ i x, R (F i) x ≤ if π x = i then 1 else 0) :
    ∀ i j, Same (F i) (F j) → i = j := by
  intro i j hij
  obtain ⟨x, hx⟩ := hp (F i) (hm i)
  have hxj : 0 < R (F j) x := by
    rw [← he (F i) (F j) (hm i) (hm j) hij x]
    exact hx
  have hpi := mixed_point_index R π (F i) i x hx (hb i x)
  have hpj := mixed_point_index R π (F j) j x hxj (hb j x)
  exact hpi.symm.trans hpj

end BMSZ.AC.PacketDescent
