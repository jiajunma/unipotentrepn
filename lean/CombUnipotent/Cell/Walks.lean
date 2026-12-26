import CombUnipotent.Cell.Branching

/-! # Full multiplicity spaces are counted by untruncated chains -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

@[ext] structure Walk (b : Board) (m : ℕ → ℕ) (N : ℕ) (Q : Pair) where
  shape : ℕ → Pair
  start : shape 0 = seed b
  strips : ∀ i < N, Strips (m i) (shape i) (shape (i+1))
  stop : ∀ i ≥ N, shape i = Q

namespace Walk

def shorten (x : Walk b m (N+1) Q) : Walk b m N (x.shape N) where
  shape i := x.shape (min i N)
  start := by simpa using x.start
  strips i hi := by
    rw [min_eq_left hi.le,min_eq_left hi]
    exact x.strips i (by omega)
  stop i hi := by rw [min_eq_right hi]

def extend (p : Before (m N) Q) (x : Walk b m N p.val) : Walk b m (N+1) Q where
  shape i := if i ≤ N then x.shape i else Q
  start := by simp [x.start]
  strips i hi := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · rw [ite_eq_left hl.le,ite_eq_left (show i+1 ≤ N from hl)]
      exact x.strips i hl
    · rw [ite_eq_left le_rfl,ite_eq_right (by omega),x.stop _ le_rfl]
      exact p.prop
  stop i hi := ite_eq_right (by omega)

def splitLast (b : Board) (m : ℕ → ℕ) (N : ℕ) (Q : Pair) :
    Walk b m (N+1) Q ≃ Σ p : Before (m N) Q, Walk b m N p.val := by
  refine Equiv.ofBijective (fun y ↦ extend y.1 y.2) ⟨?_,?_⟩ |>.symm
  · rintro ⟨p,x⟩ ⟨q,y⟩ he
    change extend p x = extend q y at he
    have h (i : ℕ) (hi : i ≤ N) : x.shape i = y.shape i := by
      simpa [extend,hi] using congrArg (fun z ↦ z.shape i) he
    have hpq : p = q := Subtype.ext (by rw [← x.stop N le_rfl,← y.stop N le_rfl,h N le_rfl])
    subst q
    have hxy : x = y := by
      apply Walk.ext
      funext i
      rcases le_total i N with hi|hi
      · exact h i hi
      · rw [x.stop i hi,y.stop i hi]
    rw [hxy]
  · intro x
    have hs := x.strips N (Nat.lt_succ_self _)
    rw [x.stop _ le_rfl] at hs
    refine ⟨⟨⟨x.shape N,hs⟩,x.shorten⟩,?_⟩
    apply Walk.ext
    funext i
    change (if i ≤ N then x.shape (min i N) else Q) = x.shape i
    split
    · next hi => rw [min_eq_left hi]
    · exact (x.stop i (by omega)).symm

def startIndex (b : Board) (m : ℕ → ℕ) (Q : Pair) :
    Fin (multiplicity b m 0 Q) ≃ Walk b m 0 Q := by
  rw [initial_mult]
  by_cases h : Q = seed b
  · subst Q
    rw [ite_eq_left rfl]
    exact ⟨fun _ ↦ ⟨fun _ ↦ seed b,rfl,by simp,fun _ _ ↦ rfl⟩,fun _ ↦ 0,
      fun _ ↦ Subsingleton.elim _ _,fun x ↦ Walk.ext (funext fun i ↦ (x.stop _ (Nat.zero_le i)).symm)⟩
  · rw [ite_eq_right h]
    letI : IsEmpty (Walk b m 0 Q) := ⟨fun x ↦ h ((x.stop 0 le_rfl).symm.trans x.start)⟩
    exact equivOfIsEmpty _ _

def indices (b : Board) (m : ℕ → ℕ) (N : ℕ) (Q : Pair) :
    Fin (multiplicity b m N Q) ≃ Walk b m N Q := by
  induction N generalizing Q with
  | zero => exact startIndex b m Q
  | succ N ih =>
    exact (stepIndex b m N Q).trans ((sigmaCongrRight (fun p : Before (m N) Q ↦ ih p.val)).trans
      (splitLast b m N Q).symm)

end Walk

end

end BMSZ.Counting.Symbols
