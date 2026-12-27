import CombUnipotent.Analysis.RootDensity

/-!
# Positive restricted roots counted with multiplicity

The indexing type includes no dummy factors, even when a family of
roots disappears. This matters for general functions in the product.
-/

noncomputable section

namespace BMSZ.Analysis.RootDensity.Signature

open Finset Real

variable (R : Signature)

abbrev Positive := Σ i : Fin R.rank,
  ((Σ _ : ↥(Finset.Ioi i), Bool × Fin R.pair) ⊕ Fin R.short ⊕ Fin R.long)

def rootVal (t : Coord R.rank) (a : R.Positive) : ℝ :=
  match a with
  | ⟨i, .inl ⟨j, true, _⟩⟩ => t i + t j
  | ⟨i, .inl ⟨j, false, _⟩⟩ => t i - t j
  | ⟨i, .inr (.inl _)⟩ => t i
  | ⟨i, .inr (.inr _)⟩ => 2 * t i

def rootLin (a : R.Positive) : Coord R.rank →ₗ[ℝ] ℝ where
  toFun t := R.rootVal t a
  map_add' t u := by
    rcases a with ⟨i, (⟨j, (_|_), k⟩ | k | k)⟩ <;> simp [rootVal] <;> ring
  map_smul' c t := by
    rcases a with ⟨i, (⟨j, (_|_), k⟩ | k | k)⟩ <;> simp [rootVal] <;> ring

@[simp]
theorem rootLin_apply (a : R.Positive) (t : Coord R.rank) :
    R.rootLin a t = R.rootVal t a := rfl

theorem prod_rootVal (f : ℝ → ℝ) (t : Coord R.rank) :
    (∏ a : R.Positive, f (R.rootVal t a)) = R.rootProd f t := by
  rw [Fintype.prod_sigma, rootProd]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [Fintype.prod_sum_type, Fintype.prod_sigma, Fintype.prod_prod_type,
    Fintype.prod_bool, rootVal, prod_const, card_univ, Fintype.card_fin, mul_assoc]
  exact congrArg (· * (f (t i) ^ R.short * f (2 * t i) ^ R.long))
    (Finset.prod_attach (Finset.Ioi i) (fun j ↦ f (t i + t j) ^ R.pair * f (t i - t j) ^ R.pair))

end BMSZ.Analysis.RootDensity.Signature
