import CombUnipotent.CountingProof.AnalyticEvenness
import CombUnipotent.CountingProof.DualAdjoint

/-! # Counting, Lemma 2.7, for arbitrary representative triples

Compare the group equality with the cell test only after identifying
the principal exponential. The evenness test descends to orbits and
also agrees on the two possible orbits of a very even diagram.
In the quotient case the common parity need not be the good parity.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit Diagonal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

theorem analytic_even_iff (P : PrincipalTriple D) (A : Triple D) (h : Rows A.E xs)
    (hf : f ≠ .cover) :
    AnalyticallyEven P A ↔ ∀ d ∈ xs, d % 2 = goodBit n f :=
  (even_diagonal_iff P A h).trans (diagonalEven_regular h.sorted h.positive hf D.quaternionic)

theorem analytic_even_cover_iff {D : Model n .cover V}
    (P : PrincipalTriple D) (A : Triple D) (h : Rows A.E xs) :
    AnalyticallyEven P A ↔ ∀ d ∈ xs, ∀ e ∈ xs, d % 2 = e % 2 :=
  (even_diagonal_iff P A h).trans (diagonalEven_cover h.sorted h.positive n)

theorem even_of_same_rows (P Q : PrincipalTriple D) (A B : Triple D)
    (ha : Rows A.E xs) (hb : Rows B.E xs) :
    AnalyticallyEven P A ↔ AnalyticallyEven Q B :=
  (even_diagonal_iff P A ha).trans (even_diagonal_iff Q B hb).symm

theorem even_independent (P Q : PrincipalTriple D) (A B : Triple D)
    (h : Conjugate A.E B.E) : AnalyticallyEven P A ↔ AnalyticallyEven Q B := by
  obtain ⟨_, ha, _⟩ := triple_has_rows A
  exact even_of_same_rows P Q A B ha (ha.conjugate h)

/-- An orbit is evaluated on a representative, with its triple supplied by the witness. -/
def OrbitEven (P : PrincipalTriple D) (X : lie D) : Prop :=
  ∃ A : Triple D, Conjugate X A.E ∧ AnalyticallyEven P A

theorem orbit_even_iff (P : PrincipalTriple D) (A : Triple D) :
    OrbitEven P A.E ↔ AnalyticallyEven P A := by
  constructor
  · rintro ⟨B, h, hb⟩
    exact (even_independent P P A B h).mpr hb
  · exact fun ha ↦ ⟨A, ⟨1, by rw [map_one]; rfl⟩, ha⟩

theorem orbit_even_conjugate (P Q : PrincipalTriple D) {X Y : lie D} (h : Conjugate X Y) :
    OrbitEven P X ↔ OrbitEven Q Y := by
  obtain ⟨g, rfl⟩ := h
  constructor
  · rintro ⟨A, ⟨k, hk⟩, ha⟩
    refine ⟨A, ⟨k * g⁻¹, ?_⟩, (integral_independent P Q _).mp ha⟩
    rw [map_mul, map_inv, Equiv.Perm.mul_apply]
    change adjoint D k ((adjoint D g).symm (adjoint D g X)) = _
    rw [Equiv.symm_apply_apply, hk]
  · rintro ⟨A, ⟨k, hk⟩, ha⟩
    exact ⟨A, ⟨k*g, by rw [map_mul, Equiv.Perm.mul_apply, hk]⟩,
      (integral_independent P Q _).mpr ha⟩

end BMSZ.Counting.DualGroup
