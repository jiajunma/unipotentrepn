import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.DetectionInjective
import CombUnipotent.AC.DetectionSmall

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

/-- The N5 zero-kernel deduction from a lower dimension estimate and detection on the top stratum. -/
theorem injective_of_rank
    (p : Projection M N) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs) (U : Filtration N) (K : Filtration (sub p.respects.ker))
    (hb : M.bounded xs)
    (eq : complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs))
    (hd : Nontrivial ↥p.p.ker → AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av (sub p.respects.ker).fibre))
    (htop : (∃ x ∈ Symbols.support Q K.levels.Gr, x ∈ shape Q xs) → K.targetCycle hs xs ≠ 0) :
    Function.Injective p.p := by
  by_contra hn
  have hns : ¬ Subsingleton ↥p.p.ker := fun hz =>
    hn (injective_of_subsingleton p hz)
  have hnt : Nontrivial ↥p.p.ker :=
    not_subsingleton_iff_nontrivial.mp hns
  exact (not_lt_of_ge (hd hnt))
    (dimension_drop p hs hx F hF U K hb eq htop hn)

end BMSZ.AC.HC.Projection
