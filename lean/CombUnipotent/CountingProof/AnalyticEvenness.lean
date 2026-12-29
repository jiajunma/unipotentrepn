import CombUnipotent.CountingProof.DualSemisimple
import CombUnipotent.CountingProof.DualPrincipal

/-! # Counting, Definition 2.4, on the complex dual group

Test the semisimple element in the standard Lie algebra and
compare the exponentials in the dual group. Both triples take
values in that Lie algebra. The reference triple is constrained
to have the principal Jordan data.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit Diagonal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

/-- Definition 2.4(a) with a specified principal triple. -/
def AnalyticallyIntegral (P : PrincipalTriple D) (a : lie D) : Prop :=
  a.val.IsSemisimple ∧ exponential (((2 : ℂ) * piI) • a) = principalValue P

/-- Definition 2.4(b) evaluated on a representative triple. -/
def AnalyticallyEven (P : PrincipalTriple D) (A : Triple D) : Prop :=
  AnalyticallyIntegral P ((2 : ℂ)⁻¹ • A.H)

theorem integral_independent (P Q : PrincipalTriple D) (a : lie D) :
    AnalyticallyIntegral P a ↔ AnalyticallyIntegral Q a := by
  rw [AnalyticallyIntegral, AnalyticallyIntegral, principal_independent P Q]

theorem even_exponential (P : PrincipalTriple D) (A : Triple D) :
    AnalyticallyEven P A ↔ exponential (piI • A.H) = principalValue P := by
  rw [AnalyticallyEven, AnalyticallyIntegral, and_iff_right (half_semisimple A),
    smul_smul, show (2 : ℂ) * piI * 2⁻¹ = piI by ring]

theorem even_scalar_iff (P : PrincipalTriple D) (A : Triple D) :
    AnalyticallyEven P A ↔
      (∀ v, linearExp (piI • A.H : lie D).val v = principalScalar n f • v) ∨
      (f = .cover ∧ ∀ v, linearExp (piI • A.H : lie D).val v = -principalScalar n f • v) := by
  rw [even_exponential, principalValue, exponential_eq_iff]
  simp only [principal_scalar P.val P.property, neg_smul]

theorem even_diagonal_iff (P : PrincipalTriple D) (A : Triple D) (h : Rows A.E xs) :
    AnalyticallyEven P A ↔ DiagonalEven n f (diagram xs h.sorted) := by
  rw [even_scalar_iff, neutral_exp_iff A h, neutral_exp_iff A h]
  rfl

theorem principal_even (P : PrincipalTriple D) : AnalyticallyEven P P.val :=
  (even_exponential P P.val).mpr rfl

end BMSZ.Counting.DualGroup
