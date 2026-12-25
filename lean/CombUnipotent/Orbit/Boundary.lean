import CombUnipotent.Orbit.Rank

/-!
# The smaller intermediate space in the proof of Lemma 10.6

In the exceptional C* quotient the two moment-map operations pass
through a space of dimension N-2. This alone forces a strict decrease
of rank. The higher rank inequalities follow by passing through
the intermediate space twice.
-/

namespace BMSZ.Orbit
open DualPart (momentDescent)
open LinearMap Module

variable {xs ys : DualPart} {n : ℕ}

theorem drop_pad (xs : DualPart) (i : ℕ) :
    ((first xs :: xs.tail).drop i).sum = (xs.drop i).sum := by
  cases xs with
  | nil => cases i <;> simp
  | cons _ _ => rfl

theorem Good.Cstar_rank (h : Good .Cstar xs n) (hp : Partition false xs) :
    (doubledOrbit .Cstar xs n).tail.sum = xs.sum := by
  rw [h.doubled_formula hp, sum_second xs]
  rfl

theorem Good.Cstar_higher (h : Good .Cstar xs n) (hp : Partition false xs) (j : ℕ) :
    ((doubledOrbit .Cstar xs n).drop (j+2)).sum =
      ((momentDescent xs n).drop j).sum := by
  rw [h.doubled_formula hp, momentDescent]
  have hh : n = xs.tail.sum := h.2
  rw [hh, Nat.sub_self, DualPart.addFirst_zero, ← first_tail]
  exact drop_pad xs.tail j

/-- Strict boundary in the rank order, insensitive to trailing zeros. -/
structure StrictBoundary (zs ys : DualPart) : Prop where
  size : ys.sum = zs.sum
  le : Dominates zs ys
  strict : ys.tail.sum < zs.tail.sum

theorem StrictBoundary.ne {zs : DualPart} (h : StrictBoundary zs ys) :
    first zs < first ys := by
  have hh := h.strict
  have hs := h.size
  rw [sum_split ys, sum_split zs] at hs
  omega

theorem boundary_of_ranks (h : Good .Cstar xs n) (hp : Partition false xs)
    (hs : ys.sum = (doubledOrbit .Cstar xs n).sum)
    (h₁ : ys.tail.sum < xs.sum)
    (hr : ∀ j, (ys.drop (j+2)).sum ≤ ((momentDescent xs n).drop j).sum) :
    StrictBoundary (doubledOrbit .Cstar xs n) ys := by
  have he := h.Cstar_rank hp
  refine ⟨hs,(dominates_iff_ranks hs.symm).mpr ?_,h₁.trans_eq he.symm⟩
  intro i
  match i with
  | 0 => exact hs.le
  | 1 => rw [List.drop_one,List.drop_one,he]; exact h₁.le
  | j+2 => rw [h.Cstar_higher hp]; exact hr j

variable {V U W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

/-- A rank bound is closed under the two moment-map operations, including
when their intermediate arguments are related only by a closure bound. -/
theorem double_rank_le (A : V →ₗ[ℂ] U) (B : U →ₗ[ℂ] V)
    (C : U →ₗ[ℂ] W) (D : W →ₗ[ℂ] U)
    (hm : ∀ j, powerRank (D.comp C) j ≤ powerRank (A.comp B) j) (j : ℕ) :
    powerRank (C.comp D) (j+2) ≤ powerRank (B.comp A) j :=
  (rank_swap C D (j+1)).trans ((hm (j+1)).trans (rank_swap A B j))

/-- Uniform version for an intermediate endomorphism in the closure of
any set satisfying the shifted rank bounds. -/
theorem smaller_boundary (h : Good .Cstar xs n) (hp : Partition false xs)
    (hn : 2 ≤ xs.sum) (hu : finrank ℂ U = xs.sum - 2)
    (hw : finrank ℂ W = (doubledOrbit .Cstar xs n).sum)
    (C : U →ₗ[ℂ] W) (D : W →ₗ[ℂ] U)
    (hi : ∀ j, powerRank (D.comp C) (j+1) ≤ ((momentDescent xs n).drop j).sum) :
    ∃ ys : DualPart, HasColumns (C.comp D) ys ∧ ys.SortedGE ∧
      StrictBoundary (doubledOrbit .Cstar xs n) ys := by
  have hr (j : ℕ) := (rank_swap C D (j+1)).trans (hi j)
  have hz : (C.comp D) ^ ((momentDescent xs n).length + 2) = 0 := by
    have hh := hr (momentDescent xs n).length
    rw [List.drop_length,List.sum_nil, Nat.le_zero] at hh
    exact range_eq_bot.mp (Submodule.finrank_eq_zero.mp hh)
  have hc := nilpotent_columns hz
  refine ⟨_,hc,jordan_sorted _ _,boundary_of_ranks h hp (hc.size.trans hw) ?_ ?_⟩
  · have hl := rank_swap C D 0
    rw [hc,List.drop_one,rank_zero] at hl
    omega
  · intro j
    rw [← hc]
    exact hr j

/-- The rank calculation for the term J in Lemma 10.6. Here V is the
source, U the smaller intermediate space, and W the final space.
The maps can be arbitrary complex linear maps, in particular a pair
of maps and their bilinear adjoints. -/
theorem lemma_10_6_boundary (h : Good .Cstar xs n) (hp : Partition false xs)
    (hn : 2 ≤ xs.sum) (hu : finrank ℂ U = xs.sum - 2)
    (hw : finrank ℂ W = (doubledOrbit .Cstar xs n).sum)
    (A : V →ₗ[ℂ] U) (B : U →ₗ[ℂ] V) (C : U →ₗ[ℂ] W) (D : W →ₗ[ℂ] U)
    (hi : ∀ j, powerRank (B.comp A) j ≤ ((momentDescent xs n).drop j).sum)
    (hm : ∀ j, powerRank (D.comp C) j ≤ powerRank (A.comp B) j) :
    ∃ ys : DualPart, HasColumns (C.comp D) ys ∧ ys.SortedGE ∧
      StrictBoundary (doubledOrbit .Cstar xs n) ys :=
  smaller_boundary h hp hn hu hw C D fun j ↦
    (hm (j+1)).trans ((rank_swap A B j).trans (hi j))

end BMSZ.Orbit
