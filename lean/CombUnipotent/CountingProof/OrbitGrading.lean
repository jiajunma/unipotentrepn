import CombUnipotent.CountingProof.DualGrading
import CombUnipotent.CountingProof.AnalyticOrbit

/-! # Parity of the adjoint grading in Counting 2.7(b)

All analytically even orbits in the table have an even grading.
For the covered unitary row the converse follows because all
matrix units belong to the Lie algebra and either common sign lifts.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit Diagonal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

/-- Evenness of the adjoint grading on an orbit, with a witnessing triple. -/
def EvenOrbit (X : lie D) : Prop :=
  ∃ A : Triple D, Conjugate X A.E ∧ EvenGrading A

theorem AnalyticallyEven.even_grading {P : PrincipalTriple D} {A : Triple D}
    (ha : AnalyticallyEven P A) : EvenGrading A := by
  obtain ⟨xs, h, _⟩ := triple_has_rows A
  apply even_of_cells A h
  have hm := (diagonalEven_iff _ _ _).mp ((even_diagonal_iff P A h).mp ha)
  rcases (matchesPrincipal_iff _ _ _).mp hm with hc | ⟨_, hc⟩ <;>
    exact fun i j ↦ (hc i).trans (hc j).symm

theorem AnalyticOrbit.even {X : lie D} (h : AnalyticOrbit X) : EvenOrbit X := by
  obtain ⟨P, A, he, ha⟩ := h
  exact ⟨A, he, AnalyticallyEven.even_grading (P := P) (A := A) ha⟩

theorem even_cover_iff_grading {D : Model n .cover V}
    (P : PrincipalTriple D) (A : Triple D) :
    AnalyticallyEven P A ↔ EvenGrading A := by
  refine ⟨AnalyticallyEven.even_grading, fun h ↦ ?_⟩
  obtain ⟨xs, hx, _⟩ := triple_has_rows A
  have hu := cells_of_even_linear A hx rfl h
  rw [even_diagonal_iff P A hx, diagonalEven_iff, matchesPrincipal_iff, and_iff_right rfl]
  have hp := principalParity_lt n .cover
  by_cases hc : Coset (principalParity n .cover) (stringWeight (μ := diagram xs hx.sorted))
  · exact .inr hc
  left
  unfold Coset at hc
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  intro j
  have := hu i j
  omega

/-- Counting 2.7(b), including its parenthetical equivalence. -/
theorem orbit_cover_even_iff {D : Model n .cover V} (X : lie D) :
    AnalyticOrbit X ↔ EvenOrbit X := by
  refine ⟨AnalyticOrbit.even, ?_⟩
  rintro ⟨A, he, ha⟩
  obtain ⟨Q, hq⟩ := principal_exists D
  let P : PrincipalTriple D := ⟨Q, hq⟩
  exact ⟨P, A, he, (even_cover_iff_grading P A).mpr ha⟩

theorem cover_grading_independent {D : Model n .cover V} (A B : Triple D)
    (h : Conjugate A.E B.E) : EvenGrading A ↔ EvenGrading B := by
  obtain ⟨Q, hq⟩ := principal_exists D
  let P : PrincipalTriple D := ⟨Q, hq⟩
  exact (even_cover_iff_grading P A).symm.trans
    ((even_independent P P A B h).trans (even_cover_iff_grading P B))

end BMSZ.Counting.DualGroup
