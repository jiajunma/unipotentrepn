import CombUnipotent.CountingProof.OddInner

/-!
# Removing the extra condition at a selected D pair

Write q and m+1 for the two heights at the pair. Their values are
Y and X+1 when the pair is selected. The correction of Counting
§10.4(b) separates the first-column tail from the C painting.
-/

namespace DualPart.OddSwap

@[ext] structure Window where
  t : ℕ
  r : ℕ
  c : ℕ
  inner : Inner

namespace Window

variable {A : Window} {E : Edge} {X Y n : ℕ}

def Head (A : Window) (n q : ℕ) : Prop :=
  q ≤ A.t ∧ A.t ≤ A.r ∧ A.r ≤ A.c ∧ A.c ≤ n ∧ A.c ≤ A.r+1 ∧ n ≤ A.c+1

def Fits (A : Window) (E : Edge) (n q m : ℕ) : Prop :=
  A.Head n q ∧ A.inner.Fits E q m ∧ A.inner.r ≤ A.t ∧ A.inner.c ≤ A.c

/-- Independent tail and C painting after the selected correction. -/
def Free (A : Window) (E : Edge) (n X Y : ℕ) : Prop :=
  A.Head n X ∧ A.inner.Fits E Y X

/-- Change cd to rr (boundary r) or rc (boundary c).
The adjusted head records only the tail beginning in row X+1. -/
def correct (X : ℕ) (A : Window) : Window :=
  if A.t < X then
    if A.r < X then ⟨X,X,A.c,{ A.inner with r := X, c := X+1 }⟩
    else ⟨X,A.r,A.c,{ A.inner with r := X+1, c := X+1 }⟩
  else A

def restore (X : ℕ) (A : Window) : Window :=
  if A.inner.r = X+1 ∧ A.t = X then
    ⟨X-1,A.r,A.c,{ A.inner with r := X-1, c := X }⟩
  else if A.inner.c = X+1 ∧ A.c = X then
    ⟨X-1,X-1,A.c,{ A.inner with r := X-1, c := X }⟩
  else A

/-- The part of the orthogonal weight that varies. -/
def weight (q : ℕ) (A : Window) : ℤ := (A.r : ℤ) - 2*A.t + A.inner.weight q

theorem correct_free (hlt : Y < X) (h : A.Fits E n Y X) :
    (A.correct X).Free E n X Y := by
  simp only [Fits,Head,Inner.Fits] at h
  unfold correct
  split_ifs <;> simp only [Free,Head,Inner.Fits] <;> omega

theorem restore_fits (hlt : Y < X) (he : E.Small Y) (h : A.Free E n X Y) :
    (A.restore X).Fits E n Y X := by
  simp only [Free,Head,Inner.Fits] at h
  unfold Edge.Small at he
  unfold restore
  split_ifs <;> simp only [Fits,Head,Inner.Fits] <;> omega

theorem restore_correct (hlt : Y < X) (h : A.Fits E n Y X) :
    (A.correct X).restore X = A := by
  simp only [Fits,Head,Inner.Fits] at h
  unfold correct
  split_ifs <;> unfold restore <;> simp only [true_and,and_true] <;> split_ifs <;>
    first | rfl | (apply Window.ext <;> try apply Inner.ext) <;> simp only <;> omega

theorem correct_restore (hlt : Y < X) (h : A.Free E n X Y) :
    (A.restore X).correct X = A := by
  simp only [Free,Head,Inner.Fits] at h
  unfold restore
  split_ifs <;> unfold correct <;> simp only <;> split_ifs <;>
    first | rfl | (apply Window.ext <;> try apply Inner.ext) <;> simp only <;> omega

theorem weight_correct (h : A.Fits E n Y X) :
    (A.correct X).weight Y = A.weight Y := by
  simp only [Fits,Head,Inner.Fits] at h
  unfold correct
  split_ifs <;> simp only [weight,Inner.weight] <;> omega

/-- The inverse may lower the two first heights only below the cut. -/
def SameHead (X : ℕ) (A B : Window) : Prop :=
  max X A.t = max X B.t ∧ max X A.r = max X B.r ∧ A.c = B.c

theorem same_correct : SameHead X (A.correct X) A := by
  unfold correct
  split_ifs <;> simp only [SameHead,and_true] <;> omega

/-- Move from the selected pair to the unselected pair. -/
def erase (X Y : ℕ) (E : Edge) (A : Window) : Window :=
  let B := A.correct X
  { B with inner := B.inner.lower X Y E }

/-- First apply Lemma 10.3 to the inner C painting, then restore the head. -/
def insert (X Y : ℕ) (A : Window) : Window :=
  restore X { A with inner := A.inner.raise X Y }

theorem fits_erase (hlt : Y < X) (he : E.Small Y) (h : A.Fits E n Y X) :
    (A.erase X Y E).Fits E n X Y := by
  obtain ⟨hh,hi⟩ := correct_free hlt h
  have h' := Inner.fits_lower hlt he hi
  refine ⟨hh,h',?_,?_⟩ <;> simp only [erase]
  all_goals unfold Head at hh; unfold Inner.Fits at h'; omega

theorem fits_insert (hlt : Y < X) (he : E.Small Y) (h : A.Fits E n X Y) :
    (A.insert X Y).Fits E n Y X :=
  restore_fits hlt he ⟨h.1,Inner.fits_raise hlt he h.2.1⟩

theorem insert_erase (hlt : Y < X) (he : E.Small Y) (h : A.Fits E n Y X) :
    (A.erase X Y E).insert X Y = A := by
  simp only [erase,insert,Inner.raise_lower hlt he (correct_free hlt h).2]
  exact restore_correct hlt h

theorem erase_insert (hlt : Y < X) (he : E.Small Y) (h : A.Fits E n X Y) :
    (A.insert X Y).erase X Y E = A := by
  have hf : Free {A with inner := A.inner.raise X Y} E n X Y :=
    ⟨h.1,Inner.fits_raise hlt he h.2.1⟩
  simp only [erase,insert,correct_restore hlt hf,Inner.lower_raise hlt h.2.1]

theorem weight_erase (hlt : Y < X) (he : E.Small Y) (h : A.Fits E n Y X) :
    (A.erase X Y E).weight X = A.weight Y := by
  rw [← weight_correct h]
  simp only [erase,weight,Inner.weight_lower hlt he (correct_free hlt h).2]

theorem same_erase : SameHead X (A.erase X Y E) A := same_correct

theorem same_insert (hlt : Y < X) (he : E.Small Y) (h : A.Fits E n X Y) :
    SameHead X (A.insert X Y) A := by
  have h' := same_erase (X := X) (Y := Y) (E := E) (A := A.insert X Y)
  rw [erase_insert hlt he h] at h'
  exact ⟨h'.1.symm,h'.2.1.symm,h'.2.2.symm⟩

end Window
end DualPart.OddSwap
