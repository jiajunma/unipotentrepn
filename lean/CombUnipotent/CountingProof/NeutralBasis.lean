import CombUnipotent.CountingProof.NeutralSimilarity
import CombUnipotent.CountingProof.StringCoordinates

/-! # An eigenbasis for any neutral operator with the prescribed rows

The rank hypothesis refers to the given raising operator, with
the column list read from the transpose. The equivalence first
intertwines the raising and neutral operators, then reads off
the weights in the canonical strings. This works for both orbits
of a very even diagram.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

open BMSZ.Orbit Diagonal

variable [FiniteDimensional ℂ V] {xs : DualPart}

theorem compare_strings (A : Triple V) (hs : xs.SortedGE)
    (h : HasColumns A.E (diagram xs hs).transpose.colLens) :
    ∃ u : V ≃ₗ[ℂ] Strings xs,
      (∀ x, (strings xs).E (u x) = u (A.E x)) ∧ ∀ x, (strings xs).H (u x) = u (A.H x) :=
  neutral_of_ranks A (strings xs) fun r ↦ (h r).trans ((string_columns xs hs) r).symm

theorem neutral_coordinates (A : Triple V) (hs : xs.SortedGE)
    (h : HasColumns A.E (diagram xs hs).transpose.colLens) :
    ∃ e : V ≃ₗ[ℂ] (↥(diagram xs hs).cells → ℂ),
      ∀ x c, e (A.H x) c = (stringWeight c : ℂ) • e x c := by
  obtain ⟨u, _, hu⟩ := compare_strings A hs h
  refine ⟨u.trans (cellEquiv hs).symm, fun x c ↦ ?_⟩
  rw [LinearEquiv.trans_apply, ← hu]
  exact cell_diagonal hs (u x) c

theorem neutral_basis (A : Triple V) (hs : xs.SortedGE)
    (h : HasColumns A.E (diagram xs hs).transpose.colLens) :
    ∃ b : Basis (↥(diagram xs hs).cells) ℂ V,
      ∀ c, A.H (b c) = (stringWeight c : ℂ) • b c := by
  classical
  obtain ⟨e, he⟩ := neutral_coordinates A hs h
  refine ⟨Basis.ofEquivFun e, fun c ↦ ?_⟩
  apply e.injective
  funext d
  rw [he, map_smul, Pi.smul_apply, Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
  by_cases hdc : d = c
  · subst d
    rfl
  · simp [Pi.single_eq_of_ne hdc]

theorem neutral_basis_of_rows (A : Triple V) (hs : xs.SortedGE)
    (h : ∀ r : ℕ, powerRank A.E r = (xs.map (· - r)).sum) :
    ∃ b : Basis (↥(diagram xs hs).cells) ℂ V,
      ∀ c, A.H (b c) = (stringWeight c : ℂ) • b c :=
  neutral_basis A hs ((ranks_of_rows hs A.E).mpr h)
end BMSZ.Counting.Neutral
