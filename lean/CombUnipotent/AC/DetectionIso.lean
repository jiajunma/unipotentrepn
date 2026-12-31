import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses
import CombUnipotent.AC.WitnessDimension
import CombUnipotent.AC.DetectionInjectivity
import CombUnipotent.AC.DetectionTransfer
import CombUnipotent.AC.DetectionEquivalence
import CombUnipotent.AC.DetectionInverse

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

/-- Identification with the given irreducible positive image at equality of ranks. -/
theorem simple_source_of_rank
    (p : Projection M N) (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty) (F : Filtration M) (hF : F.Supported xs) (U : Filtration N) (K : Filtration (sub p.respects.ker))
    (hb : M.bounded xs)
    (eq : complexRank (orbitBundles (dualCover s) xs) (U.targetCycle hs xs) = complexRank (orbitBundles (dualCover s) xs) (F.targetCycle hs xs))
    (hd : Nontrivial ↥p.p.ker → AV.DualSpace.dim (tracePoint Q '' shape Q xs) ≤ AV.DualSpace.dim ((AV.enveloping (matrixLie Q)).av (sub p.respects.ker).fibre))
    (htop : (∃ x ∈ Symbols.support Q K.levels.Gr, x ∈ shape Q xs) → K.targetCycle hs xs ≠ 0)
    (hn : N.Irreducible) :
    M.Irreducible ∧ ∃ e : X ≃ₗ[ℂ] Y, e.toLinearMap = p.p ∧
      Respects M N e.toLinearMap ∧ Respects N M e.symm.toLinearMap := by
  have hi : Function.Injective p.p := injective_of_rank p hs hx F hF U K hb eq hd htop
  refine ⟨simple_of_image p hi hn, ?_⟩
  obtain ⟨e, he, hresp⟩ := equivalence_of_injective p hi
  exact ⟨e, he, hresp, inverse_respects e hresp⟩

end BMSZ.AC.HC.Projection
