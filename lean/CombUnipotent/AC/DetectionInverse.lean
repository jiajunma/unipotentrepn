import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses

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

/-- The inverse intertwines the full compact action and the derivative. -/
theorem inverse_respects (e : X ≃ₗ[ℂ] Y) (h : Respects M N e.toLinearMap) :
    Respects N M e.symm.toLinearMap := by
  constructor
  · intro g x
    apply e.injective
    change e (e.symm (N.K g x)) = e (M.K g (e.symm x))
    rw [e.apply_symm_apply]
    exact (congrArg (N.K g) (e.apply_symm_apply x)).symm.trans (h.compact g (e.symm x)).symm
  · intro a x
    apply e.injective
    change e (e.symm (N.D a x)) = e (M.D a (e.symm x))
    rw [e.apply_symm_apply]
    exact (congrArg (N.D a) (e.apply_symm_apply x)).symm.trans (h.lie a (e.symm x)).symm

end BMSZ.AC.HC.Projection
