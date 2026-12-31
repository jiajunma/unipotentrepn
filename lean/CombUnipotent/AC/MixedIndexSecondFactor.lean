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
import CombUnipotent.AC.MixedIndexKernelLength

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

/-- A nonzero kernel of a quotient has a simple quotient of its own. -/
theorem mixed_second_factor (M : Pair s) (U : M.action.Parts) (h : M.action.FiniteLength) (hn : Nontrivial (M.part U).E) : ∃ W : (M.part U).action.Parts, ((M.part U).factor W).action.Irreducible := by exact mixed_factor (M.part U) hn (mixed_kernel_length M U h)

end BMSZ.AC.PacketDescent
