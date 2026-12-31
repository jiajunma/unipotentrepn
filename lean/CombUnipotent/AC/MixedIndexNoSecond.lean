import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexDetectedExhaustion
import CombUnipotent.AC.MixedIndexPointIndex
import CombUnipotent.AC.MixedIndexDoubleRank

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

/-- A second detected constituent in the same fibre is impossible. -/
theorem mixed_no_second [Finite L] (F : L → Pair s) (R : Pair s → Ω → ℕ) (π : Ω → L)
    (hm : ∀ i, Member I χ (F i))
    (hp : ∀ M : Pair s, Member I χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : Pair s, Member I χ M → Member I χ N → Same M N → ∀ x, R M x = R N x)
    (hb : ∀ i x, R (F i) x ≤ if π x = i then 1 else 0)
    (h : ListBound I χ s (Nat.card L)) (i : L) (M : Pair s) (hM : Member I χ M)
    (hd : ∀ x, R (F i) x + R M x ≤ if π x = i then 1 else 0) : False := by
  obtain ⟨j, hj, _⟩ := mixed_detected_exhaustion F R π hm hp he hb h M hM
  obtain ⟨x, hx⟩ := hp M hM
  have heq : R (F j) x = R M x := he (F j) M (hm j) hM hj x
  have hpos : 0 < R (F j) x := by
    rw [heq]
    exact hx
  have hxj : π x = j := mixed_point_index R π (F j) j x hpos (hb j x)
  have hMx : R M x ≤ if π x = i then 1 else 0 := by
    have hxd := hd x
    omega
  have hxi : π x = i := mixed_point_index R π M i x hx hMx
  have hji : j = i := hxj.symm.trans hxi
  have hSame : Same (F i) M := by
    rw [← hji]
    exact hj
  refine mixed_double_rank R (F i) M (hm i) hM hp he hSame ?_
  intro y
  by_cases hy : π y = i
  · simpa [hy] using hd y
  · have hyd := hd y
    simp [hy] at hyd
    omega

end BMSZ.AC.PacketDescent
