import CombUnipotent.Homogeneous.RegularTransfer
import CombUnipotent.AC.BundleMap

/-! # The canonical complex lift preserves the additive monoid of admissible data -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

variable (hd : P.IsHoweDual C) (hr : DualPart.RegularDescent xs (finrank ℂ V))
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
open Fock OrbitFibre Orbit.Levi

/-- The map in the complex bundle groups of §4. -/
def orbitLift :
    Classes (orbitBundles s (DualPart.momentDescent xs (finrank ℂ V))) →ₗ[ℂ]
      Classes (orbitBundles (dualCover t) xs) :=
  transferComplex hs ht (geometricLift hd hr hs ht)

theorem orbitLift_geometric : AC.Bundles.Geometric s t
    (DualPart.momentDescent xs (finrank ℂ V)) xs (orbitLift hd hr hs ht) hs ht :=
  AC.Bundles.geometric hs ht _ (geometricLift_mono hd hr hs ht) (geometricLift_spec hd hr hs ht)

theorem orbitLift_unique
    {M : Classes (orbitBundles s (DualPart.momentDescent xs (finrank ℂ V))) →ₗ[ℂ]
      Classes (orbitBundles (dualCover t) xs)}
    (hm : AC.Bundles.Geometric s t (DualPart.momentDescent xs (finrank ℂ V)) xs M hs ht) :
    M = orbitLift hd hr hs ht :=
  AC.Bundles.unique hs ht (regular_transfer hd hr hs ht).1 hm (orbitLift_geometric hd hr hs ht)

variable (hv : Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature)
  (hb : Realizes P b) {b' : Analysis.Kind} (hs' : Realizes C b')

include hv hb hs'

theorem orbitLift_cone {z : Classes (orbitBundles s (DualPart.momentDescent xs (finrank ℂ V)))}
    (hz : z ∈ AddSubmonoid.closure
      (classicalAOD s (DualPart.momentDescent xs (finrank ℂ V)))) :
    orbitLift hd hr hs ht z ∈ AddSubmonoid.closure (classicalAOD (dualCover t) xs) :=
  lift_complex hd hr hv ht hb hs hs' (geometricLift_spec hd hr hs ht) hz

theorem orbitLift_line
    (z : classicalAOD s (DualPart.momentDescent xs (finrank ℂ V))) :
    ∃ w : (orbitRanks P xs).points → Classes (orbitBundles (dualCover t) xs),
      (∀ j, w j = 0 ∨ ∃ F : onOrbit (dualCover t) xs, F.base = j ∧
        AdmissibleBundle F ∧ w j = pureBundle (orbitBundles (dualCover t) xs) F) ∧
      orbitLift hd hr hs ht z.val = ∑ j, w j := by
  obtain ⟨E,he,h⟩ := z.prop
  obtain ⟨u,hu,eq⟩ := (orbitLift_geometric hd hr hs ht).2.2 E
  exact ⟨fun j ↦ (1 : ℂ) ⊗ₜ[ℤ] u j,fun j ↦ lemma_8_23 hd hr hv ht hb hs hs' he (hu j),
    (congrArg (orbitLift hd hr hs ht) h.symm).trans eq⟩

end BMSZ.Homogeneous
