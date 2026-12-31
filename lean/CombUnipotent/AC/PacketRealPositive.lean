import CombUnipotent.AC.PacketForms
import CombUnipotent.AC.PacketHermitian
import CombUnipotent.AC.PacketStrict
import CombUnipotent.AC.PacketRealCompact
import CombUnipotent.AC.PacketLie

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open scoped ComplexConjugate
open Orbit Counting Quaternionic

variable {M N : Pair s}

/-- Full pair isomorphisms preserve positive forms for the compact real form. -/
theorem positive_of_same {𝔤₀ : Set Q.g} (h : Same M N) (B : Analysis.Positive.Form M.E)
    (hb : PositiveOn 𝔤₀ M B) :
    ∃ C : Analysis.Positive.Form N.E, PositiveOn 𝔤₀ N C := by
  rcases h with ⟨e, he⟩
  refine ⟨transport M N e B, ?_⟩
  exact ⟨transport_hermitian e B hb.1,
    transport_strict e B hb.2.1,
    transport_real_compact e B he hb.2.2.1,
    transport_lie e B he hb.2.2.2⟩

end BMSZ.AC.PacketDescent
