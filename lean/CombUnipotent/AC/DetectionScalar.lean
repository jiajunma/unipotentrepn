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

/-- The scalar by which an enveloping element acts survives on the kernel. -/
theorem scalar_kernel (p : Projection M N) (a : UniversalEnvelopingAlgebra ℂ (matrixLie Q)) (z : ℂ) (ha : ∀ x, M.fibre.d a x = z • x) : ∀ x, (sub p.respects.ker).fibre.d a x = z • x := by
  intro x
  apply Subtype.ext
  change p.p.ker.subtype ((sub p.respects.ker).fibre.d a x) =
    p.p.ker.subtype (z • x)
  rw [(inclusion p.respects.ker).enveloping a x]
  exact (ha (p.p.ker.subtype x)).trans (map_smul (p.p.ker.subtype) z x).symm

end BMSZ.AC.HC.Projection
