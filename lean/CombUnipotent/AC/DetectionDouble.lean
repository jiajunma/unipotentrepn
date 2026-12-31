import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.TopDetectionCycle
import CombUnipotent.AC.DetectionTwoMaps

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

/-- Both maps of a quotient tower are injective at equality of the outer ranks. -/
theorem tower_of_equal_ranks
    (p : Projection M N) (q : Projection N R) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (U : Filtration N) (A : Filtration R)
    (hb : M.bounded xs)
    (eq : complexRank (orbitBundles (dualCover s) xs) (A.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs))
    (hd : Nontrivial ↥p.p.ker → AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av (sub p.respects.ker).fibre))
    (hd₂ : Nontrivial ↥q.p.ker → AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av (sub q.respects.ker).fibre)) :
    Function.Injective p.p ∧ Function.Injective q.p ∧ Function.Injective (q.p.comp p.p) := by
  have hF := F.supported_of_bounded hb
  have hp := p.formula hs hx F hF U (p.kernel F)
  have hK := hp.1
  have hU := hp.2.1
  have hD := (q.formula hs hx U hU A (q.kernel U)).1
  apply both_injective_of_rank p q hs hx F hF U A (p.kernel F) (q.kernel U) hb eq hd hd₂
  · rintro ⟨x, hx, ht⟩
    exact Bundles.cycle_detects_top (dual_classical hs) ((p.kernel F).valid hs hK) hx ht
  · rintro ⟨x, hx, ht⟩
    exact Bundles.cycle_detects_top (dual_classical hs) ((q.kernel U).valid hs hD) hx ht

end BMSZ.AC.HC.Projection
