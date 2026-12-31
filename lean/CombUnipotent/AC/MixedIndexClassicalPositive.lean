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
import CombUnipotent.AC.MixedIndexClassicalExhaustion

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

/-- Positive forms pass from the inductions to every pair in the packet. -/
theorem mixed_classical_positive [FiniteDimensional ℂ V] (hcover : ClassicalCover s)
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
    (h : ListBound I χ s (Nat.card L))
    (𝔤₀ : Set Q.g) (hB : ∀ i, ∃ B : Analysis.Positive.Form (F i).E, PositiveOn 𝔤₀ (F i) B)
    (M : Pair s) (hM : Member I χ M) :
    ∃ B : Analysis.Positive.Form M.E, PositiveOn 𝔤₀ M B := by
  obtain ⟨i, hi, -⟩ := mixed_classical_exhaustion hcover F R π ho hz hl hi hc hp he hr h1 h2 h M hM
  obtain ⟨B, hB'⟩ := hB i
  exact positive_of_same hi B hB'

end BMSZ.AC.PacketDescent
