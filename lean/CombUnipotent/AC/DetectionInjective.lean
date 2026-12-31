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

/-- Triviality of the actual kernel gives injectivity of the projection. -/
theorem injective_of_subsingleton (p : Projection M N) (hz : Subsingleton ↥p.p.ker) : Function.Injective p.p := by
  letI : Subsingleton ↥p.p.ker := hz
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_bot]
    have h : (⟨x, hx⟩ : ↥p.p.ker) = (0 : ↥p.p.ker) := Subsingleton.elim _ _
    exact congrArg (fun z : ↥p.p.ker => (z : X)) h
  · exact bot_le

end BMSZ.AC.HC.Projection
