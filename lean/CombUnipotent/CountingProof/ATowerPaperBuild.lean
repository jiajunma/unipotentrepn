import CombUnipotent.CountingProof.ATowerPaperRead

/-! # The recursion just before Construction Theorem 12.5

The two initial values and the operation on adjacent groups are parameters.
Existence and uniqueness of the resulting function on painted partitions
are purely combinatorial.
-/

namespace BMSZ.TypeA.Tower
open Orbit

variable {cv : Bool} {xs : DualPart} {T : Trace}

theorem levels_head (cv : Bool) (E : SYD) :
    (levels cv E).head? = some (cv,E.sig) := by cases E <;> rfl

/-- The zero-dimensional group retains its original label if already
terminal. Otherwise an odd column length gives the genuine seed. -/
def terminal (cv : Bool) (xs : DualPart) : Bool :=
  if xs = [] then cv else first xs % 2 == 1

theorem terminal_step {x : ℕ} (hg : Good cv (x::xs)) :
    terminal (next cv (x::xs)) xs = terminal cv (x::xs) := by
  have hx := hg x List.mem_cons_self
  cases xs with
  | nil =>
    cases cv
    · simp [terminal,next]
    · simp [required] at hx
      omega
  | cons y xs =>
    have hy := hg y (by simp)
    simp [terminal,hx,hy]

theorem Allowed.terminal_label (ha : Allowed cv xs T) (hs : xs.SortedGE)
    (hg : Good cv xs) : T.getLast? = some (terminal cv xs,(0,0)) := by
  induction ha with
  | stop cv => rfl
  | @step cv x xs z T hd hb ht ih =>
    have he := ih hs.pairwise.tail.sortedGE (hg.step hs)
    rw [terminal_step hg] at he
    cases T with
    | nil => contradiction
    | cons p T => simpa using he

theorem last_group (t : PUP) :
    t.tower.getLast? = some (terminal t.cover t.shape.colLens,(0,0)) := by
  have h : Allowed t.cover t.shape.colLens t.tower := by
    rw [← t.shape_eq]
    exact allowed_levels _ _
  exact h.terminal_label t.shape.colLens_sorted t.good

theorem nil_iff (t : PUP) : t.shape.card = 0 ↔ t.shape.colLens = [] := by
  rw [← YoungDiagram.sum_colLens_eq_card]
  constructor
  · intro h
    by_contra hn
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
    have := t.shape.pos_of_mem_colLens x hx
    have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
    omega
  · intro h
    rw [h]
    rfl

theorem next_iff (t : PUP) :
    t.descend.cover = true ↔ t.cover = false ∧ t.shape.card % 2 = 1 := by
  change next _ _ = true ↔ _
  simp [next,YoungDiagram.sum_colLens_eq_card]

theorem decrease (t : PUP) (h : 0 < t.shape.card) :
    t.descend.shape.card < t.shape.card := by
  have hn := mt (nil_iff t).mpr (Nat.ne_of_gt h)
  change t.shape.shiftLeft.card < _
  rw [← YoungDiagram.sum_colLens_eq_card,shift_cols,← YoungDiagram.sum_colLens_eq_card]
  have hp := t.shape.pos_of_mem_colLens
  cases he : t.shape.colLens with
  | nil => contradiction
  | cons x xs =>
    rw [he] at hp
    have := hp x List.mem_cons_self
    simp [this]

section Recursion

variable {α : Type*} (seed : Bool → α)
  (step : (Bool × Signs) → (Bool × Signs) → α → α)

/-- Build from the terminal label, passing the two ordered groups at
each stage. -/
def build (cv : Bool) : SYD → α
  | [] => seed cv
  | a :: E =>
    let dv := next cv (SYD.cols (a::E))
    step (cv,SYD.sig (a::E)) (dv,SYD.sig E) (build dv E)

def evaluate (t : PUP) : α := build seed step t.cover t.signData

theorem evaluate_zero (t : PUP) (h : t.shape.card = 0) :
    evaluate seed step t = seed t.cover := by
  have he : t.signData = [] := by
    apply List.length_eq_zero_iff.mp
    rw [← len_cols,t.shape_eq,(nil_iff t).mp h]
    rfl
  rw [evaluate,he,build]

theorem evaluate_step (t : PUP) (h : 0 < t.shape.card) :
    evaluate seed step t = step t.group t.descend.group (evaluate seed step t.descend) := by
  have hn := mt (nil_iff t).mpr (Nat.ne_of_gt h)
  rw [evaluate,evaluate,PUP.group,PUP.group,← t.signature_eq,← t.descend.signature_eq,
    t.descend_eq]
  change _ = step _ (next t.cover t.shape.colLens,_) (build _ _ (next t.cover t.shape.colLens) _)
  rw [← t.shape_eq] at hn ⊢
  cases he : t.signData with
  | nil => exact (hn (by rw [he]; rfl)).elim
  | cons _ _ => rfl

theorem evaluate_unique (f : PUP → α)
    (h₀ : ∀ t : PUP, t.shape.card = 0 → f t = seed t.cover)
    (hs : ∀ t : PUP, 0 < t.shape.card → f t = step t.group t.descend.group (f t.descend)) :
    f = evaluate seed step := by
  funext t
  induction t using WellFounded.induction (measure (fun t : PUP ↦ t.shape.card)).wf with
  | h t ih =>
    rcases Nat.eq_zero_or_pos t.shape.card with h|h
    · rw [h₀ t h,evaluate_zero _ _ t h]
    · rw [hs t h,evaluate_step _ _ t h,ih t.descend (decrease t h)]

/-- This recovers the full trace, including its bottom label. -/
theorem evaluate_trace :
    PUP.tower =
      evaluate (fun cv ↦ [(cv,(0,0))]) (fun g _ T ↦ g :: T) := by
  apply evaluate_unique
  · intro t h
    have hd := t.dimension
    rw [h] at hd
    have hz : signature t.u.val = (0,0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
    rw [t.tower_zero ((nil_iff t).mp h),PUP.group,hz]
  · exact fun t h ↦ t.tower_step (mt (nil_iff t).mpr (Nat.ne_of_gt h))

end Recursion
end BMSZ.TypeA.Tower
