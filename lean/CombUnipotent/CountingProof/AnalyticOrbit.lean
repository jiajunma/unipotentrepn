import CombUnipotent.CountingProof.PrincipalElement
import CombUnipotent.CountingProof.PrincipalConjugacy
import CombUnipotent.CountingProof.AnalyticParity

/-! # Analytic evenness without a supplied principal triple

All choices of representative, completion and reference triple give the
same group test. Recover Counting Lemma 2.7 with the positive rows of
the specified nilpotent.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit Diagonal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

variable {X Y : lie D}

/-- Definition 2.4(b) with both witnesses quantified. The group equality
is tested in the dual group, including the quotient in the covered case. -/
def AnalyticOrbit (X : lie D) : Prop :=
  ∃ P : PrincipalTriple D, ∃ A : Triple D, Conjugate X A.E ∧
    AnalyticallyIntegral P ((2 : ℂ)⁻¹ • A.H)

theorem analyticOrbit_iff (P : PrincipalTriple D) (X : lie D) :
    AnalyticOrbit X ↔ OrbitEven P X := by
  constructor
  · rintro ⟨Q, A, ha, he⟩
    exact ⟨A, ha, (integral_independent Q P _).mp he⟩
  exact fun h ↦ ⟨P, h⟩

theorem analyticOrbit_conjugate (h : Conjugate X Y) :
    AnalyticOrbit X ↔ AnalyticOrbit Y := by
  obtain ⟨P, hp⟩ := principal_exists D
  let Q : PrincipalTriple D := ⟨P, hp⟩
  rw [analyticOrbit_iff Q, analyticOrbit_iff Q]
  exact orbit_even_conjugate Q Q h

theorem analyticOrbit_representative (P : PrincipalTriple D) (A : Triple D)
    (h : Conjugate X A.E) :
    AnalyticOrbit X ↔ exponential (piI • A.H) = principalValue P :=
  (analyticOrbit_conjugate h).trans
    ((analyticOrbit_iff P A.E).trans ((orbit_even_iff P A).trans (even_exponential P A)))

theorem analyticOrbit_nilpotent (h : AnalyticOrbit X) : IsNilpotent X.val := by
  obtain ⟨P, A, he, _⟩ := h
  obtain ⟨xs, ha, _⟩ := triple_has_rows A
  exact (ha.conjugate he.symm).columns.nilpotent

theorem orbit_parity_iff (h : Rows X xs) (hf : f ≠ .cover) :
    AnalyticOrbit X ↔ ∀ d ∈ xs, d % 2 = goodBit n f := by
  obtain ⟨P, hp⟩ := principal_exists D
  obtain ⟨A, rfl, ha⟩ := rows_triple h
  let Q : PrincipalTriple D := ⟨P, hp⟩
  exact (analyticOrbit_iff Q A.E).trans ((orbit_even_iff Q A).trans (analytic_even_iff Q A ha hf))

theorem orbit_cover_parity_iff {D : Model n .cover V} {X : lie D} (h : Rows X xs) :
    AnalyticOrbit X ↔ ∀ d ∈ xs, ∀ e ∈ xs, d % 2 = e % 2 := by
  obtain ⟨P, hp⟩ := principal_exists D
  obtain ⟨A, rfl, ha⟩ := rows_triple h
  let Q : PrincipalTriple D := ⟨P, hp⟩
  exact (analyticOrbit_iff Q A.E).trans ((orbit_even_iff Q A).trans (analytic_even_cover_iff Q A ha))

end BMSZ.Counting.DualGroup
