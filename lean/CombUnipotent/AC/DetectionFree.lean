import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.TopDetectionCycle
import CombUnipotent.AC.DetectionInjectivity

noncomputable section
namespace BMSZ.AC.HC.Projection
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
  [FiniteDimensional ℂ V] {xs : DualPart}
open BMSZ.Theory.Annihilator Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing

/-- Equal ranks force injectivity using only the annihilator comparison for a nonzero kernel. -/
theorem injective_of_equal_ranks
    (p : Projection M N) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (U : Filtration N)
    (hb : M.bounded xs)
    (eq : complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs))
    (hd : Nontrivial ↥p.p.ker → AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av (sub p.respects.ker).fibre)) :
    Function.Injective p.p := by
  have hF : F.Supported xs := F.supported_of_bounded hb
  have hK : (p.kernel F).Supported xs :=
    (p.formula hs hx F hF U (p.kernel F)).1
  apply injective_of_rank p hs hx F hF U (p.kernel F) hb eq hd
  rintro ⟨x, hxs, hshape⟩
  exact Bundles.cycle_detects_top (dual_classical hs)
    ((p.kernel F).valid hs hK) hxs hshape

end BMSZ.AC.HC.Projection
