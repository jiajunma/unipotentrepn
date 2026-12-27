import CombUnipotent.CountingProof.ATowerPaper

/-! # Reading the unitary tower from signatures alone

The local inequalities refer to the level two steps down and the next
column length. They provide a criterion without existential quantification
over the intermediate paintings. The decoder returns the complete signed
diagram when these conditions hold.
-/

namespace BMSZ.TypeA.Tower
open Orbit

abbrev Trace := List (Bool × Signs)

variable {E F : SYD} {xs : DualPart} {cv dv : Bool} {z : Signs} {T : Trace}

/-- The successor signature in a trace, defaulting to zero past the bottom. -/
def below : Trace → Signs
  | _ :: (_,z) :: _ => z
  | _ => (0,0)

theorem below_levels (cv : Bool) (E : SYD) :
    below (levels cv E) = SYD.sig E.tail := by
  match E with
  | [] | [_] | _ :: _ :: _ => rfl

theorem base_levels (cv : Bool) (F : SYD) :
    base F = addPair (below (levels cv F)) (first F.cols) := by
  rw [below_levels,SYD.first_cols,base_tail]

/-- Stop at the empty shape, retaining the label on the terminal group. -/
def read? (cv : Bool) : DualPart → Trace → Option SYD
  | [],T => if T = [(cv,(0,0))] then some [] else none
  | _ :: _,[] => none
  | x :: xs,(dv,z) :: T =>
    if dv = cv ∧ z.1 + z.2 = x + xs.sum then
      (read? (next cv (x :: xs)) xs T).bind (lift? z)
    else none

theorem read?_spec :
    read? cv xs T = some E ↔ E.cols = xs ∧ levels cv E = T := by
  induction xs generalizing cv T E with
  | nil =>
    cases E with
    | nil => simp [read?,SYD.cols,levels,eq_comm]
    | cons a E => simp [read?,SYD.cols]
  | cons x xs ih =>
    constructor
    · intro hr
      cases T with
      | nil => simp [read?] at hr
      | cons p T =>
        obtain ⟨dv,z⟩ := p
        rw [read?] at hr
        split at hr
        · next h =>
          obtain ⟨rfl,hz⟩ := h
          obtain ⟨F,hf,hl⟩ := Option.bind_eq_some_iff.mp hr
          obtain ⟨hc,ht⟩ := ih.mp hf
          have he := lifted_cols hl hc hz
          refine ⟨he,?_⟩
          obtain ⟨hn,hd,hs⟩ := lift?_spec.mp hl
          cases E with
          | nil => contradiction
          | cons a E =>
            rw [levels,hs,he]
            change E = F at hd
            rw [hd,ht]
        · contradiction
    · rintro ⟨he,rfl⟩
      cases E with
      | nil => contradiction
      | cons a E =>
        have hz := SYD.sig_total (a :: E)
        rw [he,List.sum_cons] at hz
        have hc : SYD.cols E = xs := (List.cons.inj he).2
        rw [levels,he,read?,ite_eq_left ⟨rfl,hz⟩,Option.bind_eq_some_iff]
        exact ⟨E,ih.mpr ⟨hc,rfl⟩,lift?_cons.mpr ⟨rfl,rfl⟩⟩

theorem read?_levels (cv : Bool) (E : SYD) :
    read? cv E.cols (levels cv E) = some E := read?_spec.mpr ⟨rfl,rfl⟩

/-- A local test involving only labels, dimensions and three successive
signatures. A missing signature past the bottom is zero. -/
inductive Allowed : Bool → DualPart → Trace → Prop where
  | stop (cv : Bool) : Allowed cv [] [(cv,(0,0))]
  | step {cv : Bool} {x : ℕ} {xs : DualPart} {z : Signs} {T : Trace}
      (hd : z.1 + z.2 = x + xs.sum)
      (hb : addPair (below T) (first xs) ≤ z)
      (ht : Allowed (next cv (x :: xs)) xs T) :
      Allowed cv (x :: xs) ((cv,z)::T)

theorem allowed_levels (cv : Bool) (E : SYD) : Allowed cv E.cols (levels cv E) := by
  induction E generalizing cv with
  | nil => exact .stop cv
  | cons a E ih =>
    apply Allowed.step _ _ (ih _)
    · exact SYD.sig_total (a::E)
    · rw [← base_levels,sig_cons]
      exact ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩

theorem Allowed.read (h : Allowed cv xs T) : ∃ E, read? cv xs T = some E := by
  induction h with
  | stop cv => exact ⟨[],read?_levels cv []⟩
  | @step cv x xs z T hd hb ht ih =>
    obtain ⟨F,hf⟩ := ih
    obtain ⟨hc,he⟩ := read?_spec.mp hf
    rw [← hc,← he,← base_levels] at hb
    refine ⟨(z-base F)::F,?_⟩
    rw [read?,ite_eq_left ⟨rfl,hd⟩,hf,Option.bind_some,lift?,ite_eq_left hb]

theorem allowed_iff :
    Allowed cv xs T ↔ ∃! E : SYD, E.cols = xs ∧ levels cv E = T := by
  constructor
  · intro h
    obtain ⟨E,he⟩ := h.read
    exact ⟨E,read?_spec.mp he,fun F hf ↦ Option.some.inj ((read?_spec.mpr hf).symm.trans he)⟩
  · rintro ⟨E,⟨rfl,rfl⟩,_⟩
    exact allowed_levels cv E

theorem read?_none : read? cv xs T = none ↔ ¬ Allowed cv xs T := by
  constructor
  · intro h ha
    obtain ⟨E,he⟩ := ha.read
    rw [h] at he
    contradiction
  · intro h
    cases he : read? cv xs T with
    | none => rfl
    | some E =>
      obtain ⟨rfl,rfl⟩ := read?_spec.mp he
      exact (h (allowed_levels cv E)).elim

/-- This check is purely combinatorial. The restriction to a good
partition is applied at the outside, as in Construction §12.2. -/
instance (cv : Bool) (xs : DualPart) (T : Trace) : Decidable (Allowed cv xs T) :=
  decidable_of_iff (read? cv xs T ≠ none) ((not_congr read?_none).trans not_not)

theorem allowed_good_tail {x : ℕ} (hs : (x :: xs).SortedGE)
    (hg : Good cv (x :: xs)) (ha : Allowed cv (x :: xs) ((dv,z)::T)) :
    dv = cv ∧ Good (next cv (x :: xs)) xs ∧ Allowed (next cv (x :: xs)) xs T := by
  cases ha with
  | step _ _ ht => exact ⟨rfl,hg.step hs,ht⟩

end BMSZ.TypeA.Tower
