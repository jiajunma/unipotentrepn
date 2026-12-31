import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.DetectionInjective
import CombUnipotent.AC.DetectionBound
import CombUnipotent.AC.DetectionMeet
import CombUnipotent.AC.DetectionRank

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

/-- Failure of injectivity at equal rank forces a strict dimension drop in the kernel. -/
theorem dimension_drop (p : Projection M N) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs) (U : Filtration N) (K : Filtration (sub p.respects.ker)) (hb : M.bounded xs)
    (eq : complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) =
      complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs))
    (htop : (∃ x ∈ Symbols.support Q K.levels.Gr, x ∈ shape Q xs) →
      K.targetCycle hs xs ≠ 0)
    (hn : ¬ Function.Injective p.p) :
    AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av (sub p.respects.ker).fibre) <
      AV.DualSpace.dim (tracePoint Q '' shape Q xs) := by
  by_contra h
  have hd := not_lt.mp h
  haveI : Nontrivial ↥p.p.ker := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hz
    exact hn (injective_of_subsingleton p hz)
  have hbK := (bounded_terms p hb).1
  obtain ⟨x, hxs, hxshape⟩ := meets_stratum hx hbK K hd
  exact (htop ⟨x, hxs, hxshape⟩) (kernel_class_of_rank p hs hx F hF U K eq).2.2

end BMSZ.AC.HC.Projection
