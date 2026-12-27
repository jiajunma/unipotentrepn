import CombUnipotent.Unitary.TowerSigns

/-! # An exact signed-row test for the printed unitary tower -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

namespace Profile

variable {E F : SYD} {p : ℕ → Signs}

theorem add_swap (n : ℕ) (u v : Signs) :
    eqPair n + u ≤ v.swap ↔ eqPair n + u.swap ≤ v := by
  change n + u.1 ≤ v.2 ∧ n + u.2 ≤ v.1 ↔ n + u.2 ≤ v.1 ∧ n + u.1 ≤ v.2
  exact and_comm

theorem printed_step (E : SYD) (i : ℕ) :
    eqPair (rows (E.drop (i+1))) + target false E (i+2) ≤ target false E i ↔
    eqPair (rows (E.drop (i+1))) + (powers E (i+2)).swap ≤ powers E i := by
  simp only [target,adjust,Bool.false_eq_true,false_or]
  split_ifs <;> first | rfl | omega | exact add_swap _ _ _

theorem head_value (E : SYD) (i : ℕ) :
    powers E i = value E i + (eqPair (rows (E.drop (i+1))) + powers E (i+2)) := by
  induction i generalizing E with
  | zero =>
    cases E with
    | nil => simp [powers,value,eqPair,sig,rows,List.getD]
    | cons a E =>
      rw [powers_zero,signature_cons,powers_succ _ 1,powers_succ _ 0,powers_zero]
      rfl
  | succ i ih =>
    rw [powers_succ _ i,powers_succ E (i+2),value_succ]
    simpa only [List.drop_tail] using ih E.tail

/-- At length i+1, the surplus of either sign on the strictly longer
odd-offset rows has to fit into the opposite sign at length i+1. -/
def Room (E : SYD) (i : ℕ) : Prop :=
  (powers E (i+2)).swap ≤ value E i + powers E (i+2)

theorem room_iff (E : SYD) (i : ℕ) :
    eqPair (rows (E.drop (i+1))) + target false E (i+2) ≤ target false E i ↔ Room E i := by
  rw [printed_step,head_value E i]
  simp only [Room,Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_swap,Prod.snd_swap,eqPair]
  omega

theorem printed_iff (E : SYD) : (∃! F, Tracks false E F) ↔ ∀ i, Room E i := by
  rw [exists_tracks,Admissible]
  exact forall_congr' fun i ↦ room_iff E i

theorem same_iff (E : SYD) : Tracks false E E ↔
    ∀ i, 2 ≤ i%4 → (powers E i).1 = (powers E i).2 := by
  rw [tracks_iff]
  constructor
  · rintro ⟨_,hp⟩ i hi
    have ha := congrArg Prod.fst (congrFun hp i)
    simpa [target,adjust,not_lt.mpr hi] using ha
  · intro h
    refine ⟨rfl,funext fun i ↦ ?_⟩
    by_cases hi : i%4 < 2
    · simp [target,adjust,hi]
    · have he := h i (le_of_not_gt hi)
      simp [target,adjust,hi,Prod.ext_iff,he]

theorem no_room (i : ℕ) (h : value E i = (0,0))
    (h₁ : (powers E (i+2)).1 ≠ (powers E (i+2)).2) :
    ¬∃ F, Tracks false E F := by
  rintro ⟨F,hF⟩
  have hu := (printed_iff E).mp ⟨F,hF,fun G hG ↦ hG.unique hF⟩ i
  simp only [Room,h,Prod.le_def,Prod.fst_add,Prod.snd_add,Prod.fst_swap,Prod.snd_swap] at hu
  omega

def rectangle (a : Signs) (n : ℕ) : SYD := List.replicate (n+2) (0,0) ++ [a]

theorem rectangle_no_room (a : Signs) (n : ℕ) (ha : a.1 ≠ a.2) :
    ¬∃ F, Tracks false (rectangle a n) F := by
  apply no_room n
  · rw [value,List.getD_eq_getElem?_getD,rectangle,List.getElem?_append_left
      (by simp),List.getElem?_replicate]
    simp
  · have he : (rectangle a n).drop (n+2) = [a] := by
      simpa only [List.length_replicate,rectangle] using List.drop_left (l₁ := List.replicate (n+2) (0,0)) (l₂ := [a])
    simpa [powers,he,sig,fc] using ha

theorem rectangle_cols (a : Signs) (n : ℕ) :
    cols (rectangle a n) = List.replicate (n+3) (a.1+a.2) := by
  suffices h : ∀ k, cols (List.replicate k (0,0) ++ [a]) =
      List.replicate (k+1) (a.1+a.2) from h _
  intro k
  have hv : rows (List.replicate k (0,0) ++ [a]) = a.1+a.2 := by
    induction k <;> simp_all [List.replicate_succ,rows]
  induction k with
  | zero => simp [cols,rows]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,cols,← List.cons_append,
      ← List.replicate_succ,hv]
    conv_rhs => rw [List.replicate_succ]
    congr 1
    exact ih (by simp [List.replicate_succ,rows] at hv; exact hv)

end Profile

end BMSZ.TypeA.Induction
