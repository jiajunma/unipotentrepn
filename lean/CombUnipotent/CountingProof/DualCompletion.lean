import CombUnipotent.CountingProof.DualClassical
import CombUnipotent.CountingProof.DualLinearTriple
import CombUnipotent.CountingProof.DualSkewStrings

/-! # Completion of nilpotents in all the dual Lie algebras

The given nilpotent is the raising operator, with no change of
orbit or orientation. Full isometries are only used to carry
the bracket equations between models. In particular the result
includes either orbit of a very even diagram.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

theorem classical_completion {C : ClassicalSpace V} (h : ClassicalMatch D C)
    (X : lie D) (hn : IsNilpotent X.val) :
    ∃ A : Triple D, A.E = X := by
  obtain ⟨l, hl⟩ := hn
  have ht := (classical_lie_iff h X.val).mp X.property
  obtain ⟨H, hh, F, hf, h₁, h₂, h₃⟩ := skew_completion ht (nilpotent_columns hl) h.sign
  let A : Neutral.Triple V := ⟨H, X.val, F, h₁, h₂, h₃⟩
  exact ⟨inside A ((classical_lie_iff h H).mpr hh) X.property
    ((classical_lie_iff h F).mpr hf), rfl⟩

/-- A nilpotent in any of the ten rows admits a triple in its own dual Lie algebra. -/
theorem triple_exists_iff (X : lie D) :
    (∃ A : Triple D, A.E = X) ↔ IsNilpotent X.val := by
  constructor
  · rintro ⟨A, rfl⟩
    exact nilpotent A
  intro hn
  by_cases h : formKind f = .linear
  · exact linear_completion h X hn
  obtain ⟨C, hc⟩ := classical_realization D h
  exact classical_completion hc X hn

theorem rows_triple {X : lie D} (h : Rows X xs) :
    ∃ A : Triple D, A.E = X ∧ Rows A.E xs := by
  obtain ⟨A, rfl⟩ := (triple_exists_iff X).mpr h.columns.nilpotent
  exact ⟨A, rfl, h⟩

theorem triple_zero (D : Model n f V) : (trivial D).E = 0 := rfl

end BMSZ.Counting.DualGroup
