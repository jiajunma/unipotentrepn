import CombUnipotent.Homogeneous.DoubleRankVariable
import CombUnipotent.Analysis.NativeRallisRange

/-! # The two determinant indices use a single intermediate group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

open Analysis.SectionTen.InductionStep.ClassicalGroup
open RallisRange

theorem unshifted_member {p : Signs} (h : p ∈ middleSignatures b xs.sum) :
    (p,false) ∈ tests b xs.sum := by
  cases b <;> simp_all [tests,middleSignatures,oddFree]

def plainMember (b : Analysis.Kind) (xs : DualPart) (p : ↥(middleSignatures b xs.sum)) :
    Cases b xs :=
  ⟨(p.val,false),unshifted_member p.prop⟩

def memberSignature (i : Cases b xs) : ↥(middleSignatures b xs.sum) :=
  ⟨i.val.1,test_member i.prop⟩

theorem signature_count {q : Signs} (h : Setup b xs q) (i : Cases b xs) :
    sig h (plainMember b xs (memberSignature i)) = sig h i := rfl

theorem regroup_tests {Y : Type*} [AddCommMonoid Y]
    (F : ↥(middleSignatures b xs.sum) → Bool → Y) :
    (∑ i : Cases b xs, F (memberSignature i) i.val.2) =
      ∑ p : ↥(middleSignatures b xs.sum),
        if b = .C ∨ b = .M then F p false + F p true else F p false := by
  let f (p : Signs) (δ : Bool) := if h : p ∈ middleSignatures b xs.sum then F ⟨p,h⟩ δ else 0
  have e : (∑ i ∈ tests b xs.sum, f i.1 i.2) =
      ∑ p ∈ middleSignatures b xs.sum,
        if b = .C ∨ b = .M then f p false + f p true else f p false := by
    cases b <;> simp [tests,middleSignatures,oddFree]
  rw [← Finset.sum_attach,← Finset.sum_attach (middleSignatures b xs.sum)] at e
  simpa only [f,dite_eq_left (test_member (Subtype.property _)),dite_eq_left (Subtype.property _),
    memberSignature,Finset.attach_eq_univ] using e

end BMSZ.Homogeneous
