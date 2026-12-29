import CombUnipotent.Homogeneous.DoubleRankChoices
import CombUnipotent.Homogeneous.IntermediateCover
import CombUnipotent.Homogeneous.ClassicalNormalization
import CombUnipotent.Analysis.IntegralCycleFamilyLaw
import CombUnipotent.Analysis.IntegralCycleFamilyDiagram

/-! # The actual compact covers and their change of vacuum -/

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

theorem shared_classical (A : ClassicalGroup) : AC.ClassicalCover (shared A) :=
  covered_classical (b := A.sig.kind) rfl (shared_correction A)

theorem native_source_classical (hd : A.sig.kind = S.sig.kind.dual) :
    AC.ClassicalCover (src S A) :=
  covered_classical (b := A.sig.kind) rfl (law hd).left.2

theorem native_target_classical (hd : A.sig.kind = S.sig.kind.dual) :
    AC.ClassicalCover (tgt S A) :=
  classical_of_dual (covered_classical (b := S.sig.kind) rfl (law hd).right.2)

variable {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly A.V) X]
  [Module ℂ X] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly A.V) X]
  {w : A.native.K → X →+ X} (d : A.CoverData)

theorem symbol_change_vacuum (hd : A.sig.kind = S.sig.kind.dual)
    (hv : Cycle.Valid (shared A) (compact d.standard.line) ys w) :
    Cycle.Valid (src S A) (compact d.standard.line) ys w := by
  obtain ⟨hm,hp,v,he,D,hD⟩ := valid_iff.mp hv
  have hr : (shared A).rep = (src S A).rep := rfl
  exact valid_iff.mpr ⟨hm,hp,v,he,change_compatible hr D,
    change_algebraic hr (shared_correction A) (law hd).left.2 hD _⟩

variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)

include a in
theorem native_dimension : finrank ℂ A.V = q.1 + q.2 := by
  rw [A.rank,a]
  rfl

include a in
theorem native_good : Good b xs (finrank ℂ A.V) := by
  rw [native_dimension h a]
  exact h.good

include a u in
theorem native_signature :
    U.space.gradingSignature = A.space.gradingSignature +
      eqPair (kappa b xs.sum (finrank ℂ A.V)) := by
  rw [U.native.matched.signature,A.native.matched.signature,native_dimension h a,u,a]
  rfl

include a u in
/-- The two imbalance exponents on the same intermediate group
are opposite, even at a zero source or a zero column. -/
theorem native_middle_cover (S : ClassicalGroup) :
    dualCover (tgt S A) = src U S := by
  have e : Two.imbalance A.sig = Two.imbalance U.sig := by
    rw [signedDifference,signedDifference,native_signature h a u]
    simp only [eqPair,Prod.fst_add,Prod.snd_add,Nat.cast_add]
    abel
  rw [tgt,src,e,dual_cover_power]

end BMSZ.Homogeneous
