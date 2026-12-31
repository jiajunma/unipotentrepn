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

/-- Nonzero ranks imply the actual carrier is nontrivial. -/
theorem nontrivial_of_rank (hs : ClassicalCover s) (F : HC.Filtration M) (hr : complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs) ≠ 0) : Nontrivial X := by
  classical
  by_contra h
  haveI : Subsingleton X := not_nontrivial_iff_subsingleton.mp h
  apply hr
  rw [F.target_zero hs xs]
  exact map_zero _

end BMSZ.AC.RankBound
