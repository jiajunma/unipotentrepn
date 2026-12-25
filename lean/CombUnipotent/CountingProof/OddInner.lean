import CombUnipotent.CountingProof.LayerWeight

/-!
# The local calculation in Lemma 10.3 for C

The left column changes from height Y+1 to X+1, the corresponding
right column from X to Y, with Y < X. The data outside the two left
columns are fixed. In case (b.1) the r height of the second left
column changes as well.
-/

namespace DualPart.OddSwap

/-- Boundary values: right height, dot height and cumulative c
height in the following pair of columns. -/
structure Edge where
  q : ℕ
  t : ℕ
  c : ℕ

def Edge.Small (E : Edge) (Y : ℕ) : Prop := E.q ≤ Y ∧ E.t ≤ Y ∧ E.c ≤ Y+1

/-- The dot, r and c heights in a C column, together with the
r height of its successor. -/
@[ext] structure Inner where
  t : ℕ
  r : ℕ
  c : ℕ
  nextR : ℕ

namespace Inner

variable {A : Inner} {E : Edge} {X Y : ℕ}

/-- Right height q, left height m+1. -/
def Fits (A : Inner) (E : Edge) (q m : ℕ) : Prop :=
  E.q ≤ A.t ∧ A.t ≤ q ∧ A.t ≤ A.r ∧ A.r ≤ A.c ∧ A.c ≤ m+1 ∧
  A.c ≤ A.r+1 ∧ m ≤ A.c ∧ E.t ≤ A.nextR ∧ A.nextR ≤ E.c ∧
  E.c ≤ A.nextR+1 ∧ A.nextR ≤ A.t ∧ E.c ≤ A.c

def raise (X Y : ℕ) (A : Inner) : Inner :=
  if A.t ≤ Y then
    ⟨A.t, A.r + (X-Y), A.c + (X-Y), A.nextR⟩
  else if Y < A.nextR then
    ⟨Y,X,X,Y⟩
  else
    ⟨Y,X-1,X,A.nextR⟩

def lower (X Y : ℕ) (E : Edge) (A : Inner) : Inner :=
  if A.r < X ∧ A.t = Y then
    ⟨Y+1,Y+1,Y+1,A.nextR⟩
  else if A.r = X ∧ A.c = X ∧ Y < E.c then
    ⟨Y+1,Y+1,Y+1,Y+1⟩
  else
    ⟨A.t,A.r - (X-Y),A.c - (X-Y),A.nextR⟩

/-- Contribution to the number of r and s entries, omitting the
fixed dot height of the following pair. -/
def weight (q : ℕ) (A : Inner) : ℤ := (q : ℤ) + A.r + A.nextR - 2 * A.t

theorem fits_raise (hlt : Y < X) (he : E.Small Y) (h : A.Fits E X Y) :
    (A.raise X Y).Fits E Y X := by
  unfold Fits at h ⊢
  unfold Edge.Small at he
  unfold raise
  split_ifs <;> simp only <;> omega

theorem fits_lower (hlt : Y < X) (he : E.Small Y) (h : A.Fits E Y X) :
    (A.lower X Y E).Fits E X Y := by
  unfold Fits at h ⊢
  unfold Edge.Small at he
  unfold lower
  split_ifs <;> simp only <;> omega

theorem lower_raise (hlt : Y < X) (h : A.Fits E X Y) :
    (A.raise X Y).lower X Y E = A := by
  unfold Fits at h
  unfold raise
  split_ifs <;> unfold lower <;> simp only [true_and,and_true] <;> split_ifs <;>
    apply Inner.ext <;> simp only <;> omega

theorem raise_lower (hlt : Y < X) (he : E.Small Y) (h : A.Fits E Y X) :
    (A.lower X Y E).raise X Y = A := by
  unfold Fits at h
  unfold Edge.Small at he
  unfold lower
  split_ifs <;> unfold raise <;> simp only <;> split_ifs <;>
    apply Inner.ext <;> simp only <;> omega

theorem weight_raise (hlt : Y < X) (h : A.Fits E X Y) :
    (A.raise X Y).weight Y = A.weight X := by
  unfold Fits at h
  unfold raise
  split_ifs <;> simp only [weight] <;> omega

theorem weight_lower (hlt : Y < X) (he : E.Small Y) (h : A.Fits E Y X) :
    (A.lower X Y E).weight X = A.weight Y := by
  rw [← weight_raise hlt (fits_lower hlt he h),raise_lower hlt he h]

end Inner
end DualPart.OddSwap
