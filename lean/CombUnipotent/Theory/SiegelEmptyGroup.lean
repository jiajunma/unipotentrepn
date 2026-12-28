import CombUnipotent.Theory.SiegelEmptyInput

/-! # The standard zero signature and all three quaternionic pairs -/

noncomputable section

namespace BMSZ.Theory.SiegelEmpty
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.Symplectic.Two.Inactive ClassicalSpace RootDensity
open ClassicalGroup.Family

def signature : Signature := ⟨.Cstar,0,0,⟨rfl,rfl⟩⟩

structure Source where
  S : ClassicalGroup
  sig : S.sig = signature
  cover : S.CoverData

theorem exists_source : Nonempty Source := by
  obtain ⟨S,hS,hc,_⟩ := ClassicalGroup.standard_exists signature
  exact ⟨⟨S,hS,hc⟩⟩

namespace Source
variable (Z : Source)

theorem kind : Z.S.sig.kind = .Cstar := by rw [Z.sig]; rfl

theorem size : Z.S.sig.dim = 0 := by rw [Z.sig]; rfl

theorem zero : Subsingleton Z.S.native.defining.V := by
  have h : finrank ℂ Z.S.V = 0 := by
    rw [← Z.S.space.gradingSignature_sum,Z.S.native.matched.signature,Z.sig]
    rfl
  change Subsingleton Z.S.V
  exact finrank_zero_iff.mp h

theorem first_zero (X : ClassicalGroup) :
    Subsingleton (Z.S.native.defining.V →ₗ[ℂ] X.native.defining.V) := by
  refine ⟨fun f g ↦ LinearMap.ext fun x ↦ ?_⟩
  rw [Z.zero.elim x 0,map_zero,map_zero]

theorem second_zero (X : ClassicalGroup) :
    Subsingleton (X.native.defining.V →ₗ[ℂ] Z.S.native.defining.V) :=
  ⟨fun _ _ ↦ LinearMap.ext fun _ ↦ Z.zero.elim _ _⟩

theorem dual (X : ClassicalGroup) (h : X.sig.kind = .Dstar) :
    Z.S.space.IsHoweDual X.space := by
  constructor
  · rw [Z.S.native.matched.eps,X.native.matched.eps]
    simp [Polar.Lie.sign,Polar.Lie.diagonal,Z.kind,h]
  · rw [Z.S.native.matched.d,X.native.matched.d]
    simp [Polar.Lie.grading,Z.kind,h]

end Source

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  (F : ClassicalGroup.Family A U R s xs q) (hc : s = .Cstar)
  (i : Cases s xs)

include F i hc

theorem left : A.sig.kind = .Dstar := by rw [(F.d i).src,(F.kind i).trans hc]; rfl

theorem right : U.sig.kind = .Dstar := by rw [(F.d i).tgt,(F.kind i).trans hc]; rfl

end BMSZ.Theory.SiegelEmpty
