import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! # Mixed-radix iterators for the legacy painting generators

Row deletions scan left-to-right and descend from their bounds.
Column offsets scan right-to-left and ascend from zero.
The trace includes the final yield, even for empty bounds.
-/

namespace BMSZ.Counting.LegacyDigits

abbrev Digits := List ℕ
abbrev Valid (d b : Digits) := List.Forall₂ (· ≤ ·) d b

/-- The exact trace of a loop that yields its current state, then advances
or terminates. No fuel occurs in this specification. -/
inductive Trace (next : Digits → Option Digits) : Digits → List Digits → Prop where
  | stop {d} (h : next d = none) : Trace next d [d]
  | more {d e l} (h : next d = some e) (t : Trace next e l) : Trace next d (d :: l)

theorem Trace.unique {next : Digits → Option Digits} {d : Digits} {l k : List Digits}
    (t : Trace next d l) (u : Trace next d k) : l = k := by
  induction t generalizing k with
  | stop hs =>
    cases u with
    | stop => rfl
    | more he => simp [hs] at he
  | more he _ ih =>
    cases u with
    | stop hs => simp [hs] at he
    | more hf v =>
      obtain rfl := Option.some.inj (he.symm.trans hf)
      rw [ih v]

def zeros (b : Digits) := List.replicate b.length (0 : ℕ)

namespace Scan
variable {up : Bool} {b d e : Digits} {x y m : ℕ}

/-- True increments an offset, false decrements a deletion count. -/
def start (up : Bool) (b : Digits) : Digits := if up then zeros b else b

def step (up : Bool) : Digits → Digits → Option Digits
  | m :: b, x :: d =>
    if up then
      if x ≠ m then some ((x+1) :: d) else (step up b d).map (0 :: ·)
    else
      if 0 < x then some ((x-1) :: d) else (step up b d).map (m :: ·)
  | _, _ => none

/-- The number of successful advances still possible. -/
def rank (up : Bool) : Digits → Digits → ℕ
  | m :: b, x :: d => (if up then m-x else x) + (m+1) * rank up b d
  | _, _ => 0

def size (b : Digits) : ℕ := (b.map (· + 1)).prod

theorem valid_start (up : Bool) (b : Digits) : Valid (start up b) b := by
  induction b with
  | nil => cases up <;> exact .nil
  | cons m b ih =>
    cases up
    · exact .cons le_rfl ih
    · exact .cons (Nat.zero_le m) ih

theorem start_rank (up : Bool) (b : Digits) :
    rank up b (start up b) + 1 = size b := by
  induction b with
  | nil => rfl
  | cons m b ih =>
    have hu : rank up (m :: b) (start up (m :: b)) = m + (m+1) * rank up b (start up b) := by
      cases up <;> simp [rank,start,zeros,List.replicate_succ]
    rw [hu,show size (m :: b) = (m+1) * size b by simp [size],← ih]
    ring

private theorem split_rank (hx : x ≤ m) (hy : y ≤ m) {a b : ℕ}
    (he : x + (m+1)*a = y + (m+1)*b) : a = b ∧ x = y := by
  have ht : a = b := by
    rcases lt_trichotomy a b with h|h|h
    · have hh := Nat.mul_le_mul_left (m+1) (show a+1 ≤ b from h)
      rw [Nat.mul_succ] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_left (m+1) (show b+1 ≤ a from h)
      rw [Nat.mul_succ] at hh
      omega
  subst b
  exact ⟨rfl,Nat.add_right_cancel he⟩

theorem rank_inj (hd : Valid d b) (he : Valid e b)
    (hr : rank up b d = rank up b e) : d = e := by
  induction hd generalizing e with
  | nil => cases he; rfl
  | @cons x m d b hx hd ih =>
    cases he with
    | @cons y _ e _ hy he =>
      rw [rank,rank] at hr
      obtain ⟨ht,hf⟩ := split_rank (m := m) (x := if up then m-x else x)
        (y := if up then m-y else y) (by split <;> omega) (by split <;> omega) hr
      exact congrArg₂ List.cons (by cases up <;> simp at hf <;> omega) (ih he ht)

theorem rank_lt (up : Bool) (hd : Valid d b) : rank up b d < size b := by
  induction hd with
  | nil => exact Nat.zero_lt_one
  | @cons x m d b hx hd ih =>
    rw [rank,show size (m :: b) = (m+1) * size b by simp [size]]
    have hm := Nat.mul_le_mul_left (m+1) (show _ + 1 ≤ size b from ih)
    rw [Nat.mul_succ] at hm
    split <;> omega

theorem next_rank (up : Bool) (hd : Valid d b) :
    match step up b d with
    | none => rank up b d = 0
    | some e => Valid e b ∧ rank up b d = rank up b e + 1 := by
  induction hd with
  | nil => rfl
  | @cons x m d b hx hd ih =>
    cases up with
    | false =>
      by_cases h : 0 < x
      · simp only [step,Bool.false_eq_true,ite_false,ite_eq_left h]
        exact ⟨.cons (by omega) hd,by simp [rank]; omega⟩
      · have he : x = 0 := by omega
        subst x
        cases hn : step false b d with
        | none => simp [hn] at ih; simp [step,hn,rank,ih]
        | some y =>
          rw [hn] at ih
          change Valid y b ∧ _ at ih
          simp only [step,hn,Bool.false_eq_true,ite_false,lt_self_iff_false,Option.map_some]
          exact ⟨.cons le_rfl ih.1,by simp [rank,ih.2,mul_add]; omega⟩
    | true =>
      by_cases h : x ≠ m
      · simp only [step,ite_true,ite_eq_left h]
        exact ⟨.cons (by omega) hd,by simp [rank]; omega⟩
      · have he := not_not.mp h
        subst x
        cases hn : step true b d with
        | none => simp [hn] at ih; simp [step,hn,rank,ih]
        | some y =>
          rw [hn] at ih
          change Valid y b ∧ _ at ih
          simp only [step,hn,ite_true,ne_eq,not_true_eq_false,ite_false,Option.map_some]
          exact ⟨.cons (Nat.zero_le _) ih.1,by simp [rank,ih.2,mul_add]; omega⟩

/-- A bounded implementation. The rank proof below shows the bound
always reaches the terminating state. -/
def run (next : Digits → Option Digits) : ℕ → Digits → List Digits
  | 0, d => [d]
  | k+1, d => d :: (match next d with | none => [] | some e => run next k e)

theorem run_trace (up : Bool) (hd : Valid d b) (k : ℕ) (hk : k = rank up b d) :
    Trace (step up b) d (run (step up b) k d) := by
  induction k generalizing d with
  | zero =>
    have hr := next_rank up hd
    cases hn : step up b d with
    | none => exact .stop hn
    | some e => simp only [hn] at hr; omega
  | succ k ih =>
    have hr := next_rank up hd
    cases hn : step up b d with
    | none => simp only [hn] at hr; omega
    | some e =>
      simp only [hn] at hr
      rw [run,hn]
      exact .more hn (ih hr.1 (by omega))

theorem trace_spec {l : List Digits} (t : Trace (step up b) d l) (hd : Valid d b) :
    l.length = rank up b d + 1 ∧ l.Nodup ∧
    ∀ x, x ∈ l ↔ Valid x b ∧ rank up b x ≤ rank up b d := by
  induction t with
  | @stop d h =>
    have hr := next_rank up hd
    simp only [h] at hr
    refine ⟨by simp [hr],by simp,?_⟩
    intro x
    rw [List.mem_singleton]
    refine ⟨fun he ↦ by subst x; exact ⟨hd,le_rfl⟩,fun hx ↦ rank_inj (up := up) hx.1 hd ?_⟩
    omega
  | @more d e l h _ ih =>
    have hr := next_rank up hd
    simp only [h] at hr
    obtain ⟨hl,hn,hm⟩ := ih hr.1
    refine ⟨by rw [List.length_cons,hl,hr.2],List.nodup_cons.mpr ⟨?_,hn⟩,?_⟩
    · intro hd'
      have := (hm d).mp hd'
      omega
    · intro x
      rw [List.mem_cons,hm]
      constructor
      · rintro (rfl|⟨hv,hh⟩)
        · exact ⟨hd,le_rfl⟩
        · exact ⟨hv,by omega⟩
      · rintro ⟨hv,hh⟩
        by_cases he : rank up b x = rank up b d
        · exact .inl (rank_inj hv hd he)
        · exact .inr ⟨hv,by omega⟩

def enumerate (up : Bool) (b : Digits) :=
  run (step up b) (rank up b (start up b)) (start up b)

theorem trace (up : Bool) (b : Digits) :
    Trace (step up b) (start up b) (enumerate up b) :=
  run_trace up (valid_start up b) _ rfl

theorem spec (up : Bool) (b : Digits) :
    (enumerate up b).length = size b ∧ (enumerate up b).Nodup ∧
    ∀ d, d ∈ enumerate up b ↔ Valid d b := by
  obtain ⟨hl,hn,hm⟩ := trace_spec (trace up b) (valid_start up b)
  refine ⟨hl.trans (start_rank up b),hn,fun d ↦ (hm d).trans (and_iff_left_of_imp ?_)⟩
  intro hd
  have hh := rank_lt up hd
  rw [← start_rank up b] at hh
  exact Nat.le_of_lt_succ hh

end Scan

variable {bounds digits : Digits}

/-- The row deletion loop scans forwards. -/
def rStep (bounds digits : Digits) := Scan.step false bounds digits

/-- The column offset loop scans backwards. -/
def cStep (bounds digits : Digits) :=
  (Scan.step true bounds.reverse digits.reverse).map List.reverse

def rDigits (bounds : Digits) := Scan.enumerate false bounds
def cDigits (bounds : Digits) := (Scan.enumerate true bounds.reverse).map List.reverse

theorem r_trace (bounds : Digits) : Trace (rStep bounds) bounds (rDigits bounds) :=
  Scan.trace false bounds

private theorem reverse_trace {l : List Digits}
    (t : Trace (Scan.step true bounds.reverse) digits l) :
    Trace (cStep bounds) digits.reverse (l.map List.reverse) := by
  induction t with
  | stop hs =>
    rw [List.map_singleton]
    exact .stop (by simp [cStep,hs])
  | more hs _ ih =>
    rw [List.map_cons]
    exact .more (by simp [cStep,hs]) ih

theorem c_trace (bounds : Digits) : Trace (cStep bounds) (zeros bounds) (cDigits bounds) := by
  simpa [Scan.start,zeros,cDigits] using reverse_trace (Scan.trace true bounds.reverse)

theorem mem_rDigits : digits ∈ rDigits bounds ↔ List.Forall₂ (· ≤ ·) digits bounds :=
  (Scan.spec false bounds).2.2 digits

theorem mem_cDigits : digits ∈ cDigits bounds ↔ List.Forall₂ (· ≤ ·) digits bounds := by
  rw [cDigits,List.mem_map]
  constructor
  · rintro ⟨d,hd,rfl⟩
    have h := List.rel_reverse (((Scan.spec true bounds.reverse).2.2 d).mp hd)
    simpa using h
  · intro hd
    exact ⟨digits.reverse,((Scan.spec true bounds.reverse).2.2 _).mpr
      (List.rel_reverse hd),List.reverse_reverse _⟩

theorem nodup_rDigits (bounds : Digits) : (rDigits bounds).Nodup :=
  (Scan.spec false bounds).2.1

theorem nodup_cDigits (bounds : Digits) : (cDigits bounds).Nodup :=
  List.Nodup.map (show Function.Injective (List.reverse (α := ℕ)) from
    fun _ _ he ↦ by simpa using congrArg List.reverse he) (Scan.spec true bounds.reverse).2.1

theorem length_rDigits (bounds : Digits) :
    (rDigits bounds).length = (bounds.map (· + 1)).prod :=
  (Scan.spec false bounds).1

theorem length_cDigits (bounds : Digits) :
    (cDigits bounds).length = (bounds.map (· + 1)).prod := by
  rw [cDigits,List.length_map,(Scan.spec true bounds.reverse).1]
  simp [Scan.size,List.map_reverse]

/-- Advance the first positive deletion and restore all earlier bounds. -/
theorem r_pivot (b c d : Digits) (m x : ℕ) (hx : 0 < x) :
    rStep (b ++ m :: c) (zeros b ++ x :: d) = some (b ++ (x-1) :: d) := by
  induction b with
  | nil => simp [rStep,zeros,Scan.step,hx]
  | cons a b ih =>
    unfold rStep at *
    simp only [zeros,List.length_cons,List.replicate_succ,List.cons_append] at *
    simp [Scan.step,ih]

private theorem c_pivot_aux (b c d : Digits) (m x : ℕ) (hx : x ≠ m) :
    Scan.step true (b ++ m :: c) (b ++ x :: d) = some (zeros b ++ (x+1) :: d) := by
  induction b with
  | nil => simp [zeros,Scan.step,hx]
  | cons a b ih =>
    simp [Scan.step,ih,zeros,List.replicate_succ]

/-- Advance the rightmost unsaturated offset and reset every later one. -/
theorem c_pivot (b c d : Digits) (m x : ℕ) (hx : x ≠ m) :
    cStep (b ++ m :: c) (d ++ x :: c) = some (d ++ (x+1) :: zeros c) := by
  have hr (u v : Digits) (k : ℕ) :
      (u ++ k :: v).reverse = v.reverse ++ k :: u.reverse := by simp
  rw [cStep,hr,hr,c_pivot_aux _ _ _ _ _ hx,Option.map_some,hr]
  simp [zeros]

theorem r_stop (h : Valid digits bounds) :
    rStep bounds digits = none ↔ digits = zeros bounds := by
  induction h with
  | nil => simp [rStep,zeros,Scan.step]
  | @cons x m d b hx hd ih =>
    unfold rStep at *
    by_cases h : 0 < x
    · simp [Scan.step,h,zeros,List.replicate_succ,h.ne']
    · have hz : x = 0 := by omega
      subst x
      simp [Scan.step,ih,zeros,List.replicate_succ]

private theorem c_stop_aux (h : Valid digits bounds) :
    Scan.step true bounds digits = none ↔ digits = bounds := by
  induction h with
  | nil => simp [Scan.step]
  | @cons x m d b hx hd ih =>
    by_cases h : x = m <;> simp [Scan.step,ih,h]

theorem c_stop (h : Valid digits bounds) :
    cStep bounds digits = none ↔ digits = bounds := by
  simp [cStep,c_stop_aux (List.rel_reverse h)]

end BMSZ.Counting.LegacyDigits
