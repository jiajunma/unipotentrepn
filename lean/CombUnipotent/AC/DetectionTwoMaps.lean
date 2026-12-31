import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.DetectionSteps
import CombUnipotent.AC.DetectionInjectivity
import CombUnipotent.AC.DetectionBound
import CombUnipotent.AC.DetectionComposition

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

/-- The two actual projections are injective under the two kernel tests. -/
theorem both_injective_of_rank
    (p : Projection M N) (q : Projection N R) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs) (U : Filtration N) (A : Filtration R) (K : Filtration (sub p.respects.ker)) (D : Filtration (sub q.respects.ker))
    (hb : M.bounded xs)
    (eq : complexRank (orbitBundles (dualCover s) xs) (A.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs))
    (hd : Nontrivial ↥p.p.ker → AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av (sub p.respects.ker).fibre))
    (hd₂ : Nontrivial ↥q.p.ker → AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av (sub q.respects.ker).fibre))
    (htop : (∃ x ∈ Symbols.support Q K.levels.Gr, x ∈ shape Q xs) → K.targetCycle hs xs ≠ 0)
    (htop₂ : (∃ x ∈ Symbols.support Q D.levels.Gr, x ∈ shape Q xs) → D.targetCycle hs xs ≠ 0) :
    Function.Injective p.p ∧ Function.Injective q.p ∧ Function.Injective (q.p.comp p.p) := by
  have hr := step_ranks p q hs hx F hF U A K D eq
  have hp : Function.Injective p.p :=
    injective_of_rank p hs hx F hF U K hb hr.1 hd htop
  have hU : U.Supported xs := (p.formula hs hx F hF U K).2.1
  have hN : N.bounded xs := (bounded_terms p hb).2
  have hq : Function.Injective q.p :=
    injective_of_rank q hs hx U hU A D hN hr.2 hd₂ htop₂
  exact ⟨hp, hq, composite_injective p q hp hq⟩

end BMSZ.AC.HC.Projection
