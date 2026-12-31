import CombUnipotent.AC.DetectionFree
import CombUnipotent.AC.OrbitBoundMeets
import CombUnipotent.AC.OrbitBoundN5Core
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.DetectionRecover
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.TopDetectionCycle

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

/-- No loss of ranks is equivalent to injectivity at the prescribed invariant character. -/
theorem rank_iff_injective
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q)))
    (p : HC.Projection M N) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (F : HC.Filtration M) (U : HC.Filtration N)
    (he : D.Equations χ M.fibre.ann)
    (hl : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u χ)))
    (hb : M.bounded xs) :
    complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) =
      complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs) ↔
        Function.Injective p.p := by
  constructor
  · intro h
    exact p.injective_of_equal_ranks hs hx F U hb h (kernel_lower u p he hl)
  · intro hp
    have hF : F.Supported xs := F.supported_of_bounded hb
    apply (p.rank_iff_cycle hs hx F hF U (p.kernel F)).2
    exact p.image_cycle_of_injection hs hx F hF U (p.kernel F) hp

end BMSZ.AC.RankBound
