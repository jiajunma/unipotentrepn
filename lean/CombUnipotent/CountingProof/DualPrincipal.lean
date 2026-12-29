import CombUnipotent.CountingProof.DualScalar

/-! # The central element of Counting, Definition 2.4

A principal triple is specified by its power ranks. The same
scalar occurs on every principal string, including the final
singleton in the even special orthogonal group.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit Diagonal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

abbrev PrincipalTriple (D : Model n f V) := {P : Triple D // Principal P}

def principalValue (P : PrincipalTriple D) : group D :=
  exponential (piI • P.val.H)

theorem principal_independent (P Q : PrincipalTriple D) :
    principalValue P = principalValue Q := by
  refine (exponential_eq_iff _ _).mpr (.inl fun v ↦ ?_)
  rw [principal_scalar P.val P.property, principal_scalar Q.val Q.property]

theorem principal_central (P : PrincipalTriple D) :
    principalValue P ∈ Subgroup.center (group D) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  obtain ⟨k, rfl⟩ := quotient_onto D g
  rw [principalValue, exponential, ← map_mul, ← map_mul]
  apply congrArg (quotient D)
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change k.val (linearExp (piI • P.val.H : lie D).val v) =
    linearExp (piI • P.val.H : lie D).val (k.val v)
  rw [principal_scalar P.val P.property, principal_scalar P.val P.property, map_smul]

theorem principal_cover {D : Model n .cover V} (P : PrincipalTriple D) :
    principalValue P = 1 := by
  rw [principalValue, ← exponential_zero D, exponential_eq_iff]
  have hu (v : V) : linearExp (0 : lie D).val v = v := DFunLike.congr_fun operator_zero v
  have h : principalScalar n .cover = 1 ∨ principalScalar n .cover = -1 := by
    rw [principalScalar, piI, stringSign_exp, stringSign]
    split <;> simp
  cases h with
  | inl he => exact .inl fun v ↦ by rw [principal_scalar P.val P.property, he, one_smul, hu]
  | inr he =>
    exact .inr ⟨rfl, fun v ↦ by rw [principal_scalar P.val P.property, he, neg_one_smul, hu]⟩

end BMSZ.Counting.DualGroup
