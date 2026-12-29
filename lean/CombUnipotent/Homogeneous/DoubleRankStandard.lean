import CombUnipotent.Homogeneous.DoubleRankCovers
import CombUnipotent.Homogeneous.PaintSpace

/-! # Geometric maps through the prescribed standard groups -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic RallisRange OrbitFibre
open Stabilizer.FamilyBounds hiding GroupOf

variable {A U S : ClassicalGroup} {b : Analysis.Kind} {xs ys : DualPart} {q : Signs}

variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)

def testGroup (h : Setup b xs q) (p : ↥(middleSignatures b xs.sum)) : ClassicalGroup :=
  standardGroup (sig h (plainMember b xs p))

variable (p : ↥(middleSignatures b xs.sum))

theorem testGroup_kind : (testGroup h p).sig.kind = b := by
  rw [testGroup,standardGroup_sig]
  rfl

theorem testGroup_realizes : Realizes (testGroup h p).space b := by
  have hk := FamilyBounds.kind (testGroup h p)
  rw [testGroup_kind h p] at hk
  exact hk

theorem testGroup_signature : (testGroup h p).space.gradingSignature = p.val := by
  rw [(testGroup h p).native.matched.signature,testGroup,standardGroup_sig]
  rfl

theorem testGroup_size : xs.sum = finrank ℂ (testGroup h p).V := by
  rw [(testGroup h p).rank,testGroup,standardGroup_sig]
  exact (row h (plainMember b xs p)).2.symm

include a in
theorem testGroup_source : A.sig.kind = (testGroup h p).sig.kind.dual := by
  rw [a,testGroup_kind]
  rfl

include u in
theorem testGroup_last : (testGroup h p).sig.kind = U.sig.kind.dual := by
  rw [u,testGroup_kind]
  exact (dual_dual b).symm

include a in
theorem source_realizes : Realizes A.space b.dual := by
  have he : A.sig.kind = b.dual := by rw [a]; rfl
  exact he ▸ FamilyBounds.kind A

include u in
theorem last_realizes : Realizes U.space b.dual := by
  have he : U.sig.kind = b.dual := by rw [u]; rfl
  exact he ▸ FamilyBounds.kind U

def standardFirst (h : Setup b xs q) (a : A.sig = start h) (p : ↥(middleSignatures b xs.sum)) :
    GroupOf (src (testGroup h p) A) (DualPart.momentDescent xs (finrank ℂ A.V)) →ₗ[ℂ]
      GroupOf (dualCover (tgt (testGroup h p) A)) xs :=
  orbitLift (dual_spaces (testGroup_realizes h p) (source_realizes h a)) (native_good h a).1
    (native_source_classical (testGroup_source h a p))
    (native_target_classical (testGroup_source h a p))

/-- The second geometric map is unique on this same intermediate group. -/
theorem standard_last_unique :
    ∃! M, Geometric (dualCover (tgt (testGroup h p) A)) (tgt U (testGroup h p)) xs
      (doubledOrbit b xs (finrank ℂ A.V)) M
      (dual_classical (native_target_classical (testGroup_source h a p)))
      (native_target_classical (testGroup_last h u p)) :=
  second_geometric (dual_spaces (testGroup_realizes h p) (last_realizes h u)).symm
    (native_good h a) h.part (testGroup_size h p)
    (native_target_classical (testGroup_source h a p))
    (native_target_classical (testGroup_last h u p))

/-- Both geometric maps use the prescribed vacuum exponents.
The second source cover is identified by `native_middle_cover`. -/
def standardDouble (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
    (p : ↥(middleSignatures b xs.sum)) :
    DoubleMap (src (testGroup h p) A) (tgt U (testGroup h p)) b xs :=
  (standard_last_unique h a u p).exists.choose.comp (standardFirst h a p)

theorem standardDouble_geometric :
    DoubleGeometric (native_source_classical (testGroup_source h a p))
      (native_target_classical (testGroup_last h u p)) b xs p.val (standardDouble h a u p) := by
  refine ⟨(testGroup h p).V,FamilyBounds.GroupOf (testGroup h p),_,_,_,_,(testGroup h p).space,
    tgt (testGroup h p) A,native_target_classical (testGroup_source h a p),standardFirst h a p,
    (standard_last_unique h a u p).exists.choose,dual_spaces (testGroup_realizes h p)
    (source_realizes h a),testGroup_realizes h p,
    (dual_spaces (testGroup_realizes h p) (last_realizes h u)).symm,testGroup_size h p,
    testGroup_signature h p,?_,(standard_last_unique h a u p).exists.choose_spec,rfl⟩
  exact orbitLift_geometric (dual_spaces (testGroup_realizes h p) (source_realizes h a))
    (native_good h a).1 _ _

end BMSZ.Homogeneous
