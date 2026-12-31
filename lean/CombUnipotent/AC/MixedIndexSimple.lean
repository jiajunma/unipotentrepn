import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.MixedIndexFactor
import CombUnipotent.AC.MixedIndexZero
import CombUnipotent.AC.MixedIndexZeroKernel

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

/-- Induced pairs with the indicated composition factors are simple packet members. -/
theorem mixed_simple [Finite L] (F : L → Pair s)
    (R : Pair s → Ω → ℕ) (π : Ω → L)
    (hf : ∀ i, Nontrivial (F i).E)
    (hl : ∀ i, (F i).action.FiniteLength)
    (ha : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → Member I χ ((F i).factor U))
    (hg : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → ∀ W : ((F i).part U).action.Parts, (((F i).part U).factor W).action.Irreducible → Member I χ (((F i).part U).factor W))
    (hp : ∀ M : Pair s, Member I χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : Pair s, Member I χ M → Member I χ N → Same M N → ∀ x, R M x = R N x)
    (hr : ∀ i x, R (F i) x = if π x = i then 1 else 0)
    (h1 : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → ∀ x, R ((F i).factor U) x + R ((F i).part U) x = R (F i) x)
    (h2 : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → ∀ W : ((F i).part U).action.Parts, (((F i).part U).factor W).action.Irreducible → ∀ x, R (((F i).part U).factor W) x ≤ R ((F i).part U) x)
    (h : ListBound I χ s (Nat.card L)) :
    ∀ i, Member I χ (F i) := by
  classical
  choose U hs using fun i => mixed_factor (F i) (hf i) (hl i)
  have hm : ∀ i, Member I χ ((F i).factor (U i)) :=
    fun i => ha i (U i) (hs i)
  have hk : ∀ i, ∀ W : ((F i).part (U i)).action.Parts,
      (((F i).part (U i)).factor W).action.Irreducible →
        Member I χ (((F i).part (U i)).factor W) :=
    fun i W hW => hg i (U i) (hs i) W hW
  have hr' : ∀ i x, R ((F i).factor (U i)) x + R ((F i).part (U i)) x =
      if π x = i then 1 else 0 :=
    fun i x => (h1 i (U i) (hs i) x).trans (hr i x)
  have ht : ∀ i, ∀ W : ((F i).part (U i)).action.Parts,
      (((F i).part (U i)).factor W).action.Irreducible →
        ∀ x, R (((F i).part (U i)).factor W) x ≤ R ((F i).part (U i)) x :=
    fun i W hW x => h2 i (U i) (hs i) W hW x
  have hz : ∀ i, Subsingleton ((F i).part (U i)).E :=
    mixed_zero F R π U hl hm hk hp he hr' ht h
  intro i
  exact member_of_same (same_symm (mixed_zero_kernel (F i) (U i) (hz i))) (hm i)

end BMSZ.AC.PacketDescent
