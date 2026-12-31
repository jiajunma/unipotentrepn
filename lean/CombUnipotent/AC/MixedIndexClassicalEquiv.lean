import CombUnipotent.AC.MixedIndexPairs
import CombUnipotent.AC.PacketAdjoin
import CombUnipotent.AC.PacketFiniteFamily
import CombUnipotent.AC.PacketUnique
import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketRepresentative
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketRealPositive
import CombUnipotent.AC.Source
import CombUnipotent.Howe.RestrictedBidual
import CombUnipotent.Howe.AlgebraicSchur
import CombUnipotent.AC.MixedIndexClassicalInduction
import CombUnipotent.AC.MixedIndexSeparated
import CombUnipotent.AC.MixedIndexFiniteEquiv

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
open BMSZ.Analysis.SectionTen.HarishChandra

/-- The ordinary or genuine sector has one class per residual index. -/
theorem mixed_classical_equiv [FiniteDimensional ℂ V] (hcover : ClassicalCover s)
    [Finite L] (F : L → Pair s)
    (R : Pair s → Ω → ℕ) (π : Ω → L)
    (ho : Function.Surjective π) (hz : ∀ i, Subsingleton (F i).E → ∀ x, R (F i) x = 0)
    (hl : ∀ i, (F i).action.FiniteLength)
    (hi : ∀ i, I ≤ (F i).action.fibre.ann)
    (hc : ∀ i, Sector χ (F i))
    (hp : ∀ M : Pair s, Member I χ M → ∃ x, 0 < R M x)
    (he : ∀ M N : Pair s, Member I χ M → Member I χ N → Same M N → ∀ x, R M x = R N x)
    (hr : ∀ i x, R (F i) x = if π x = i then 1 else 0)
    (h1 : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → ∀ x, R ((F i).factor U) x + R ((F i).part U) x = R (F i) x)
    (h2 : ∀ i, ∀ U : (F i).action.Parts, ((F i).factor U).action.Irreducible → ∀ W : ((F i).part U).action.Parts, (((F i).part U).factor W).action.Irreducible → ∀ x, R (((F i).part U).factor W) x ≤ R ((F i).part U) x)
    (h : ListBound I χ s (Nat.card L)) :
    ∃ hm : ∀ i, Member I χ (F i), ∃ e : L ≃ PacketClass I χ s, ∀ i, e i = toClass I χ (F i) (hm i) := by
  have hm := mixed_classical_induction hcover F R π ho hz hl hi hc hp he hr h1 h2 h
  have hsep := mixed_separated F R π hm hp he (fun i x => le_of_eq (hr i x))
  obtain ⟨e, heq⟩ := mixed_finite_equiv F hm hsep h
  exact ⟨hm, e, heq⟩

end BMSZ.AC.PacketDescent
