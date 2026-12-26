import CombUnipotent.Cell.GoodInput

/-! # The map from primitive subsets to symbol paths -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open DualPart Orbit
open scoped Classical

variable {xs : DualPart} {γ : RootType} {i j : ℕ}

def placement (γ : RootType) (w : PPSet) (i : ℕ) := ∃ j ∈ w, pos γ j = i

theorem placement_iff (γ : RootType) (w : PPSet) (j : ℕ) :
    placement γ w (pos γ j) ↔ j ∈ w := by
  simp [placement,(pos_injective γ).eq_iff]

theorem separate (γ : RootType) (i j : ℕ) : pos γ i + 1 ≠ pos γ j := by
  cases γ <;> simp [pos,RootType.pairStart] <;> omega

def choiceOf (h : OrbitInput xs γ) (w : Selected xs γ) :
    Choices (goodBoard xs γ).entry (halves xs) :=
  ⟨placement γ w.val,by
    rintro _ ⟨j,hj,rfl⟩
    exact (at_pos h _).mpr (mem_powerset.mp w.prop hj)⟩

def selectionOf (_h : OrbitInput xs γ) (c : Choices (goodBoard xs γ).entry (halves xs)) :
    Selected xs γ :=
  ⟨(primitivePairs xs γ).filter fun i ↦ c.val (pos γ i),
    mem_powerset.mpr (filter_subset _ _)⟩

theorem mem_selectionOf (h : OrbitInput xs γ) (c : Choices (goodBoard xs γ).entry (halves xs))
    (j : ℕ) : j ∈ (selectionOf h c).val ↔ c.val (pos γ j) := by
  rw [selectionOf,mem_filter]
  exact and_iff_right_of_imp fun he ↦ (at_pos h j).mp (c.prop _ he)

def goodChoices (h : OrbitInput xs γ) :
    Selected xs γ ≃ Choices (goodBoard xs γ).entry (halves xs) where
  toFun := choiceOf h
  invFun := selectionOf h
  left_inv w := by
    apply Subtype.ext
    ext j
    rw [mem_selectionOf]
    exact placement_iff _ _ _
  right_inv c := by
    apply Subtype.ext
    funext i
    apply propext
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (mem_selectionOf h c j).mp hj
    · intro hi
      obtain ⟨j,rfl⟩ := active_pos h (c.prop _ hi)
      exact ⟨j,(mem_selectionOf h c j).mpr hi,rfl⟩

abbrev GoodPath (xs : DualPart) (γ : RootType) :=
  Path (goodBoard xs γ).entry (factors xs)

def goodPaths (h : OrbitInput xs γ) : Selected xs γ ≃ GoodPath xs γ :=
  (goodChoices h).trans (choicesEquiv (goodBoard xs γ).twoRows (widths h.sorted))

def moved (γ : RootType) (w : PPSet) := swapAt (placement γ w)

theorem moved_pair (γ : RootType) (w : PPSet) (j : ℕ) :
    (moved γ w (pos γ j),moved γ w (pos γ j+1)) =
      if j ∈ w then (pos γ j+1,pos γ j) else (pos γ j,pos γ j+1) := by
  have hn : ¬ placement γ w (pos γ j+1) := by
    rintro ⟨k,_,hk⟩
    exact separate γ j k hk.symm
  have hp : ¬ (0 < pos γ j ∧ placement γ w (pos γ j-1)) := by
    rintro ⟨hj,k,_,hk⟩
    exact separate γ k j (by omega)
  simp only [moved,swapAt,hn,hp,ite_false,Nat.add_sub_cancel,placement_iff,Nat.zero_lt_succ,
    true_and]
  split <;> rfl

theorem moved_first (h : γ.pairStart 0 = 2) (w : PPSet) : moved γ w 0 = 0 := by
  have hn : ¬ placement γ w 0 := by
    rintro ⟨k,_,hk⟩
    cases γ <;> simp [pos,RootType.pairStart] at h hk
  simp [moved,swapAt,hn]

def out (xs : DualPart) (γ : RootType) (w : PPSet) := halves xs ∘ moved γ w

theorem goodPaths_final (h : OrbitInput xs γ) (w : Selected xs γ) :
    (goodPaths h w).added (halves xs 0) = out xs γ w.val := by
  funext i
  change min (halves xs 0) (halves xs (moved γ w.val i)) = _
  exact min_eq_right ((widths h.sorted).sorted (Nat.zero_le _))

theorem out_pair (xs : DualPart) (γ : RootType) (w : PPSet) (j : ℕ) :
    (out xs γ w (pos γ j),out xs γ w (pos γ j+1)) =
      let x := halves xs (pos γ j)
      let y := halves xs (pos γ j+1)
      if j ∈ w then (y,x) else (x,y) := by
  have he := congrArg (Prod.map (halves xs) (halves xs)) (moved_pair γ w j)
  by_cases hj : j ∈ w <;> simpa [out,hj] using he

end

end BMSZ.Counting.Symbols
