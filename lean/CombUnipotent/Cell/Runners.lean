import CombUnipotent.Cell.ShapeRows

/-! # Two-runner abacus with the Springer normalization -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart Orbit

variable {xs ys : DualPart} {γ : RootType} {P Q : Weyl.Pair}

/-- Row lengths are indexed from 0 and the infinite tail of empty rows
is included. Our β-set has charge 0. -/
def beta (xs : DualPart) (i : ℕ) : ℤ := (width xs i : ℤ) - i - 1

/-- For the odd orthogonal group the core (1) shifts the two origins
in opposite directions. In even orthogonal type we fix one order. -/
def origin : RootType → ℤ × ℤ
  | .Bplus | .Bminus => (0,3)
  | .C | .M => (1,2)
  | .D => (2,1)

def runner (a : ℤ) (μ : YoungDiagram) (j : ℕ) : ℤ := 2 * (μ.rowLen j : ℤ) - 2*j - a

def leftRun (γ : RootType) (P : Weyl.Pair) := runner (origin γ).1 P.1
def rightRun (γ : RootType) (P : Weyl.Pair) := runner (origin γ).2 P.2

def TwoQuotient (γ : RootType) (xs : DualPart) (P : Weyl.Pair) : Prop :=
  Set.range (beta xs) = Set.range (leftRun γ P) ∪ Set.range (rightRun γ P)

def SamePair (a b c d : ℤ) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem SamePair.add {a b c d : ℤ} (h : SamePair a b c d) (x : ℤ) :
    SamePair (a+x) (b+x) (c+x) (d+x) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [SamePair]

/-- At successive rows the assignment of the two β-numbers to the
runners can be reversed. The unordered pair is fixed. -/
structure RunnerMatch (γ : RootType) (xs : DualPart) (P : Weyl.Pair) : Prop where
  head : skip γ = 1 → beta xs 0 = leftRun γ P 0
  step : ∀ j, SamePair (beta xs (2*j+skip γ)) (beta xs (2*j+skip γ+1))
    (leftRun γ P (j+skip γ)) (rightRun γ P j)

theorem RunnerMatch.quotient (h : RunnerMatch γ xs P) : TwoQuotient γ xs P := by
  have := skip_le γ
  ext z
  simp only [Set.mem_union,Set.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i < skip γ
    · rw [show i = 0 by omega,h.head (by omega)]
      exact Or.inl ⟨0,rfl⟩
    obtain ⟨j,hj⟩ : ∃ j, i = 2*j+skip γ ∨ i = 2*j+skip γ+1 :=
      ⟨(i-skip γ)/2, by omega⟩
    rcases hj with rfl|rfl <;> rcases h.step j with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl ⟨_,h₁.symm⟩
    · exact Or.inr ⟨_,h₁.symm⟩
    · exact Or.inr ⟨_,h₂.symm⟩
    · exact Or.inl ⟨_,h₂.symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · by_cases hi : i < skip γ
      · rw [show i = 0 by omega]
        exact ⟨0,h.head (by omega)⟩
      obtain ⟨j,rfl⟩ : ∃ j, i = j+skip γ := ⟨i-skip γ,by omega⟩
      rcases h.step j with ht|ht
      · exact ⟨_,ht.1⟩
      · exact ⟨_,ht.2⟩
    · rcases h.step i with ht|ht
      · exact ⟨_,ht.2⟩
      · exact ⟨_,ht.1⟩

theorem match_step (γ : RootType) (j l r : ℕ) (hl : r ≤ l) :
    let a := Window (bump γ) l r
    let x := ((if oddRows γ then l else r) + (if fullGroup γ then 0 else 1))/2
    let y := ((if oddRows γ then r else l) + (if fullGroup γ then 1 else 0))/2
    SamePair ((a.1 : ℤ) - (2*j+skip γ:ℕ) - 1) ((a.2 : ℤ) - (2*j+skip γ+1:ℕ) - 1)
      (2*(x:ℤ) - 2*(j+skip γ:ℕ) - (origin γ).1)
      (2*(y:ℤ) - 2*(j:ℤ) - (origin γ).2) := by
  cases γ <;> simp [Window,bump,RootType.pairStart,fullGroup,oddRows,skip,origin,SamePair]
  all_goals split_ifs <;> simp <;> omega


theorem good_match (h : OrbitInput xs γ) : RunnerMatch γ (bvCols xs γ) (shapes xs γ ∅) := by
  constructor
  · intro he
    have ho : oddRows γ = false := by cases γ <;> first | rfl | contradiction
    rw [beta,leftRun,runner,first_shape h,first_width h ho,Nat.mul_zero,width_first h.positive]
    cases γ <;> first | contradiction | simp [origin,fullGroup]
  · intro j
    have hm : (2*j+skip γ+1)%2 = (oddRows γ).toNat := by
      cases γ <;> simp [skip,oddRows] <;> omega
    have hw := bv_window h (Nat.succ_pos _) hm
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at hw
    have hs := row_shift xs γ j
    unfold beta leftRun rightRun runner
    rw [first_shape h,second_shape h,hs.1,hs.2]
    have ha := match_step γ j _ _ (width_anti xs (Nat.le_succ (2*j+skip γ)))
    rw [← hw] at ha
    exact ha

theorem decreasing_unique {f g : ℕ → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (h : Set.range f = Set.range g) (i : ℕ) : f i = g i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨j,hj⟩ := (show f i ∈ Set.range g by rw [← h]; exact ⟨_,rfl⟩)
    obtain ⟨k,hk⟩ := (show g i ∈ Set.range f by rw [h]; exact ⟨_,rfl⟩)
    apply le_antisymm
    · rw [← hj]
      exact hg.antitone (le_of_not_gt (fun hji ↦ (hf hji).ne (hj.symm.trans (ih j hji).symm)))
    · rw [← hk]
      exact hf.antitone (le_of_not_gt (fun hki ↦ (hg hki).ne (hk.symm.trans (ih k hki))))

theorem runner_anti (a : ℤ) (μ : YoungDiagram) : StrictAnti (runner a μ) := by
  intro i j hij
  have := μ.rowLen_anti i j hij.le
  unfold runner
  omega

theorem runner_injective {a : ℤ} {μ ν : YoungDiagram}
    (h : Set.range (runner a μ) = Set.range (runner a ν)) : μ = ν := by
  ext ⟨i,j⟩
  rw [YoungDiagram.mem_cells,YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen]
  have hi := decreasing_unique (runner_anti _ _) (runner_anti _ _) h i
  unfold runner at hi
  omega

theorem run_ne (γ : RootType) (P Q : Weyl.Pair) (i j : ℕ) :
    leftRun γ P i ≠ rightRun γ Q j := by
  cases γ <;> simp [leftRun,rightRun,runner,origin] <;> omega

theorem TwoQuotient.unique (h : TwoQuotient γ xs P) (h' : TwoQuotient γ xs Q) : P = Q := by
  have he := h.symm.trans h'
  apply Prod.ext
  · apply runner_injective (a := (origin γ).1)
    change Set.range (leftRun γ P) = Set.range (leftRun γ Q)
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      rcases he.le (Set.mem_union_left _ ⟨i,rfl⟩) with hi|⟨j,hj⟩
      · exact hi
      · exact (run_ne _ _ _ _ _ hj.symm).elim
    · rintro _ ⟨i,rfl⟩
      rcases he.ge (Set.mem_union_left _ ⟨i,rfl⟩) with hi|⟨j,hj⟩
      · exact hi
      · exact (run_ne _ _ _ _ _ hj.symm).elim
  · apply runner_injective (a := (origin γ).2)
    change Set.range (rightRun γ P) = Set.range (rightRun γ Q)
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      rcases he.le (Set.mem_union_right _ ⟨i,rfl⟩) with ⟨j,hj⟩|hi
      · exact (run_ne _ _ _ _ _ hj).elim
      · exact hi
    · rintro _ ⟨i,rfl⟩
      rcases he.ge (Set.mem_union_right _ ⟨i,rfl⟩) with ⟨j,hj⟩|hi
      · exact (run_ne _ _ _ _ _ hj).elim
      · exact hi

end BMSZ.Counting.Symbols
