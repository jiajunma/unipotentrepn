import CombUnipotent.AC.OrbitBoundMeets
import CombUnipotent.AC.OrbitBoundN5Core
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.DetectionRecover
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.TopDetectionCycle
import CombUnipotent.AC.OrbitBoundRankMeets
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

/-- Meeting the stratum is equivalent to nonvanishing at this central character. -/
theorem meeting_iff_nontrivial
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (F : HC.Filtration M)
    (he : D.Equations χ M.fibre.ann)
    (hl : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u χ)))
    (hb : M.bounded xs) :
    (∃ x ∈ Symbols.support Q F.levels.Gr, x ∈ shape Q xs) ↔ Nontrivial X := by
  constructor
  · intro h
    exact nontrivial_of_rank hs F
      (rank_of_meeting hs F (F.supported_of_bounded hb) h)
  · intro h
    letI : Nontrivial X := h
    exact meets_of_character u hx he hl hb F

end BMSZ.AC.RankBound
