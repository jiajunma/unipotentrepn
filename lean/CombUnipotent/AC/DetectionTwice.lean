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

/-- For two consecutive quotient maps the lost class is the sum of the actual kernel classes. -/
theorem two_differences (p : Projection M N) (q : Projection N R) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs) (U : Filtration N) (A : Filtration R) (K : Filtration (sub p.respects.ker)) (D : Filtration (sub q.respects.ker)) :
    K.Supported xs ∧ D.Supported xs ∧ A.Supported xs ∧
      F.targetCycle hs xs - A.targetCycle hs xs = D.targetCycle hs xs + K.targetCycle hs xs := by
  obtain ⟨hK, hU, hFeq⟩ := p.formula hs hx F hF U K
  obtain ⟨hD, hA, hUeq⟩ := q.formula hs hx U hU A D
  refine ⟨hK, hD, hA, ?_⟩
  rw [hFeq, hUeq]
  abel

end BMSZ.AC.HC.Projection
