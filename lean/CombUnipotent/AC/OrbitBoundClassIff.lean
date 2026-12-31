import CombUnipotent.AC.OrbitBoundMeets
import CombUnipotent.AC.OrbitBoundN5Core
import CombUnipotent.AC.DetectionTrivialCycle
import CombUnipotent.AC.DetectionRecover
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.TopDetectionCycle
import CombUnipotent.AC.OrbitBoundRankIff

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

/-- An equivariant cycle detects the zero object at this invariant character. -/
theorem class_iff_nontrivial
    (u : Duflo (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (F : HC.Filtration M)
    (he : D.Equations χ M.fibre.ann)
    (hl : AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤
      AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).variety (D.core u χ)))
    (hb : M.bounded xs) :
    F.targetCycle hs xs ≠ 0 ↔ Nontrivial X := by
  constructor
  · intro h
    rcases subsingleton_or_nontrivial X with hX | hX
    · haveI : Subsingleton X := hX
      exact (h (F.target_zero hs xs)).elim
    · exact hX
  · intro hX
    have hr := (rank_iff_nontrivial u hs hx F he hl hb).2 hX
    intro hzero
    apply hr
    rw [hzero, map_zero]

end BMSZ.AC.RankBound
