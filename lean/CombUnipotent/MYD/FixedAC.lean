import CombUnipotent.MYD.FixedACEnumeration

/-! # A certified collision search at a single real form

Compute each cycle once, then compare its terms up to permutation
against the remaining entries. The search needs no equality test on
abstract paintings. The enumeration is proved duplicate-free.
-/

namespace BMSZ.Construction.FixedAC
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs}

section Search
variable {α : Type}

private def scan : List (α × ACResult) → Option (α × α)
  | [] => none
  | a :: rest =>
    match rest.find? (fun b ↦ decide (a.2.Perm b.2)) with
    | some b => some (a.1,b.1)
    | none => scan rest

private theorem scan_spec (f : α → ACResult) (l : List α) (hn : l.Nodup) :
    match scan (l.map fun a ↦ (a,f a)) with
    | some (a,b) => a ≠ b ∧ (f a).Perm (f b)
    | none => ∀ a ∈ l, ∀ b ∈ l, (f a).Perm (f b) → a = b := by
  induction l with
  | nil => simp [scan]
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    specialize ih hn
    rw [List.map_cons,scan]
    cases he : (l.map fun x ↦ (x,f x)).find? (fun y ↦ decide ((f a).Perm y.2)) with
    | some b =>
      have hp := List.find?_some he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
      exact ⟨fun eq ↦ ha ((show a = b from eq).symm ▸ hb),of_decide_eq_true hp⟩
    | none =>
      have hf (b : α) (hb : b ∈ l) : ¬(f a).Perm (f b) := by
        intro hp
        exact (List.find?_eq_none.mp he) (b,f b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
          (decide_eq_true hp)
      cases hs : scan (l.map fun x ↦ (x,f x)) with
      | some p => rw [hs] at ih; exact ih
      | none =>
        rw [hs] at ih
        intro b hb c hc hp
        rcases List.mem_cons.mp hb with rfl|h₁ <;> rcases List.mem_cons.mp hc with rfl|h₂
        · rfl
        · exact (hf c h₂ hp).elim
        · exact (hf b h₁ hp.symm).elim
        · exact ih _ h₁ _ h₂ hp

end Search

/-- Return two distinct labels with equal marked cycles, if any exist. -/
def collision? (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    Option (Labels xs s z × Labels xs s z) :=
  scan ((labels h hr z).map fun a ↦ (a,terms h hr a))

theorem collision?_spec (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    match collision? h hr z with
    | some (a,b) => a ≠ b ∧ ordinaryCycle h hr z a = ordinaryCycle h hr z b
    | none => Function.Injective (ordinaryCycle h hr z) := by
  have hh := scan_spec (terms h hr) (labels h hr z) (nodup_labels h hr z)
  unfold collision?
  cases he : scan ((labels h hr z).map fun a ↦ (a,terms h hr a)) with
  | some p =>
    obtain ⟨a,b⟩ := p
    rw [he] at hh
    exact ⟨hh.1,(eq_iff_perm h hr a b).mpr hh.2⟩
  | none =>
    rw [he] at hh
    intro a b hab
    exact hh _ (mem_labels h hr a) _ (mem_labels h hr b) ((eq_iff_perm h hr a b).mp hab)

theorem of_collision? (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    {a b : Labels xs s z} (he : collision? h hr z = some (a,b)) :
    a ≠ b ∧ ordinaryCycle h hr z a = ordinaryCycle h hr z b := by
  have hh := collision?_spec h hr z
  rwa [he] at hh

theorem collision?_eq_none_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    collision? h hr z = none ↔ Function.Injective (ordinaryCycle h hr z) := by
  constructor
  · intro he
    have hh := collision?_spec h hr z
    rwa [he] at hh
  · intro hi
    cases he : collision? h hr z with
    | none => rfl
    | some p =>
      obtain ⟨a,b⟩ := p
      obtain ⟨hn,hc⟩ := of_collision? h hr he
      exact (hn (hi hc)).elim

theorem collision?_exists_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    (∃ a b, collision? h hr z = some (a,b)) ↔ ¬Function.Injective (ordinaryCycle h hr z) := by
  rw [← collision?_eq_none_iff]
  cases collision? h hr z with
  | none => simp
  | some p => exact iff_of_true ⟨p.1,p.2,rfl⟩ (Option.some_ne_none _)

/-- The decision on one signature is vacuously positive for empty fibres. -/
def injective (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) : Bool :=
  (collision? h hr z).isNone

theorem injective_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) : injective h hr z = true ↔ Function.Injective (ordinaryCycle h hr z) := by
  rw [injective,Option.isNone_iff_eq_none,collision?_eq_none_iff]

end BMSZ.Construction.FixedAC
