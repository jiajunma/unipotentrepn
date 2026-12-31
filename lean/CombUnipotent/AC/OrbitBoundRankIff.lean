import CombUnipotent.AC.OrbitBoundMeets
import CombUnipotent.AC.OrbitBoundN5Core
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.DetectionRecover
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.TopDetectionCycle
import CombUnipotent.AC.OrbitBoundRankNonzero
import CombUnipotent.AC.OrbitBoundRankTrivial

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

/-- A rank detects the zero object in the bounded character category. -/
theorem rank_iff_nontrivial
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (F : HC.Filtration M)
    (he : D.Equations χ M.fibre.ann)
    (hl : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u χ)))
    (hb : M.bounded xs) :
    complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs) ≠ 0 ↔ Nontrivial X := by
  constructor
  · intro hr
    exact nontrivial_of_rank hs F hr
  · intro h
    letI : Nontrivial X := h
    exact rank_of_character u hs hx F he hl hb

end BMSZ.AC.RankBound
