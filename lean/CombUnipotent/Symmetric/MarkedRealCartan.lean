import CombUnipotent.Symmetric.MarkedUnitaryStable

/-! # Real Cartan subalgebras and adapted eigenbases -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ} {q : Bool}

theorem cartan_basis (σ : Conjugation (End ℂ V)) (A : LieSubalgebra ℝ σ.fixed)
    (h : A.IsCartanSubalgebra) (hd : finrank ℂ V = n) :
    ∃ B : Basis (Fin n) ℂ V, σ.Stable (diagonalLie B) ∧ complexify A = diagonalLie B ∧
      σ.intersection (diagonalLie B) = A := by
  have hc := (cartan_iff A σ.isForm).mp h
  obtain ⟨B, he⟩ := cartan_basis_of_rank (complexify A) hd
  refine ⟨B, ?_, he, ?_⟩
  · rw [← he]
    exact σ.complexify_stable A
  · rw [← he, σ.intersection_complexify]

theorem of_diagonal {R : LieSubalgebra ℝ (End ℂ V)} (hr : IsForm R)
    {A : LieSubalgebra ℝ R} {B : Basis (Fin n) ℂ V}
    (e : complexify A = diagonalLie B) : A.IsCartanSubalgebra := by
  rw [cartan_iff A hr, e]
  exact diagonal_isCartan B

theorem linear_cartan_iff (X : LinearData q V) (A : LieSubalgebra ℝ (linearLie X))
    (hd : finrank ℂ V = n) :
    A.IsCartanSubalgebra ↔ ∃ (x : Marked n) (B : Basis (Fin n) ℂ V),
      x.LinearFrame X B ∧ complexify A = diagonalLie B ∧
        (linearConjugation X).intersection (diagonalLie B) = A := by
  constructor
  · intro h
    obtain ⟨B, hs, he, hi⟩ := cartan_basis (linearConjugation X) A h hd
    obtain ⟨x, hx⟩ := linear_adapted B X hs
    exact ⟨x, B, hx, he, hi⟩
  · rintro ⟨_, _, _, he, _⟩
    exact of_diagonal (linear_isForm X) he

theorem unitary_cartan_iff (X : UnitaryData V) (A : LieSubalgebra ℝ (unitaryLie X))
    (hd : finrank ℂ V = n) :
    A.IsCartanSubalgebra ↔ ∃ (x : Marked n) (B : Basis (Fin n) ℂ V)
      (h : x.UnitaryFrame X B), h.signed = x ∧ complexify A = diagonalLie B ∧
        (unitaryConjugation X).intersection (diagonalLie B) = A := by
  constructor
  · intro h
    obtain ⟨B, hs, he, hi⟩ := cartan_basis (unitaryConjugation X) A h hd
    obtain ⟨x, hx, heq⟩ := unitary_adapted B X hs
    exact ⟨x, B, hx, heq, he, hi⟩
  · rintro ⟨_, _, _, _, he, _⟩
    exact of_diagonal (unitary_isForm X) he

theorem linear_intersection (X : LinearData q V) {x : Marked n}
    {B : Basis (Fin n) ℂ V} (h : x.LinearFrame X B) :
    let A := (linearConjugation X).intersection (diagonalLie B)
    A.IsCartanSubalgebra ∧ complexify A = diagonalLie B := by
  have he := ((linearConjugation X).complexify_intersection_iff _).mpr (linear_stable B X h)
  exact ⟨of_diagonal (linear_isForm X) he, he⟩

theorem unitary_intersection (X : UnitaryData V) {x : Marked n}
    {B : Basis (Fin n) ℂ V} (h : x.UnitaryFrame X B) :
    let A := (unitaryConjugation X).intersection (diagonalLie B)
    A.IsCartanSubalgebra ∧ complexify A = diagonalLie B := by
  have he := ((unitaryConjugation X).complexify_intersection_iff _).mpr (unitary_stable B X h)
  exact ⟨of_diagonal (unitary_isForm X) he, he⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
