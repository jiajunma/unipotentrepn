import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Series
import CombUnipotent.AC.DualUnions
import CombUnipotent.Theory.MixedBoundGrowthCriterion
import CombUnipotent.Theory.DufloMatrix
import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.AC.DetectionIdeal
import CombUnipotent.AC.DetectionMeet
import CombUnipotent.Theory.MixedBoundClosed
import CombUnipotent.AC.OrbitBoundCompact
import CombUnipotent.AC.OrbitBoundLie

noncomputable section
namespace BMSZ.AC.RankBound
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
  [FiniteDimensional ℂ V] {xs : DualPart}
open BMSZ.Theory BMSZ.Theory.Annihilator BMSZ.Theory.TypeAPacket Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing
variable {ι : Type}
  {D : Central.Extension (UniversalEnvelopingAlgebra ℂ (matrixLie Q)) ι}
  {χ : Character (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}
  {J : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))}

/-- The vectors killed by the ideal form a subpair for the full compact action. -/
theorem invariant_block (hk : ∀ g : G, ∀ a ∈ J, ∃ y ∈ J, ∀ x : X, M.fibre.d a (M.K g x) = M.K g (M.fibre.d y x)) :
    M.Invariant (block M.fibre.d J) := by
  exact ⟨block_compact hk, block_derivative M J⟩

end BMSZ.AC.RankBound
