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

/-- The equivariant difference is the class of the actual kernel. -/
theorem cycle_difference (p : Projection M N) (hs : ClassicalCover s)
    (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs)
    (U : Filtration N) (K : Filtration (sub p.respects.ker)) :
    K.Supported xs ∧ U.Supported xs ∧
      F.targetCycle hs xs - U.targetCycle hs xs = K.targetCycle hs xs := by
  obtain ⟨hK, hU, h⟩ := p.formula hs hx F hF U K
  refine ⟨hK, hU, ?_⟩
  rw [h]
  abel

end BMSZ.AC.HC.Projection
