import CombUnipotent.Cell.Quotient

/-! # Reading two successive rows of the BV partition at a fixed height -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart Orbit

variable {xs : DualPart} {h x y i : ℕ}

def Window (a l r : ℕ) : ℕ × ℕ :=
  if l = r then (l,r) else (l - (l+a)%2,r + (r+a)%2)

theorem window_step (l r : ℕ) :
    Window 0 (l+1+1) (r+1+1) = ((Window 0 l r).1+1+1,(Window 0 l r).2+1+1) := by
  unfold Window
  split_ifs <;> apply Prod.ext <;> dsimp <;> omega

theorem window_even (l : ℕ) : Window 0 l 0 = (l-l%2,0) := by
  unfold Window
  split <;> apply Prod.ext <;> dsimp; omega

theorem width_zero (hs : (x :: xs).SortedGE) (hx : x ≤ i) : width xs i = 0 := by
  have ht := (List.pairwise_cons.mp hs.pairwise).1
  cases xs with
  | nil => rfl
  | cons y ys =>
    have hy : y ≤ x := ht _ (by simp)
    exact Nat.eq_zero_of_not_pos fun hp ↦ (lt_irrefl _ (lt_of_le_of_lt (hy.trans hx)
      (show i < y from (width_iff hs.pairwise.tail.sortedGE i 0).mp hp)))

theorem width_anti (xs : DualPart) {i j : ℕ} (h : i ≤ j) : width xs j ≤ width xs i := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [width_cons,width_cons]
    split_ifs <;> omega

theorem window_two (l : ℕ) :
    Window 0 (l+1+1) 1 = (l-l%2+1+1,2) := by
  rw [Window,ite_eq_right (by omega)]
  exact Prod.ext (by dsimp; omega) rfl

theorem window_one (hh : 0 < h) (hp : x%2 = h%2) :
    ((if h-1 < x-1 then 1 else 0),(if h < x-1 then 1 else 0)) =
    Window 0 (if h-1 < x then 1 else 0) (if h < x then 1 else 0) := by
  rcases lt_trichotomy x h with hx|rfl|hx
  · rw [ite_eq_right (show ¬h-1<x-1 by omega),ite_eq_right (show ¬h<x-1 by omega),
      ite_eq_right (show ¬h-1<x by omega),ite_eq_right hx.not_gt]
    rfl
  · simp only [lt_self_iff_false,ite_false,ite_eq_right (show ¬x<x-1 by omega),
      ite_eq_left (show x-1<x by omega)]
    rfl
  · rw [ite_eq_left (show h-1<x-1 by omega),ite_eq_left (show h<x-1 by omega),
      ite_eq_left (show h-1<x by omega),ite_eq_left hx]
    rfl

theorem base_single (hh : 0 < h) (_hx : 0 < x) (hp : x%2 = h%2) :
    (width (bvPairs [x]) (h-1),width (bvPairs [x]) h) =
      Window 0 (width [x] (h-1)) (width [x] h) := by
  have hw (i : ℕ) : width [] i = 0 := rfl
  have hu (t : ℕ) (ht : h-1 ≤ t) :
      width (bvPairs [x]) t = if t < x-1 then 1 else 0 := by
    rw [bvPairs]
    split
    · rw [width_cons,width_cons,hw,ite_eq_right (show ¬ t < 1 by omega),zero_add,zero_add]
    split
    · next he => rw [hw,ite_eq_right (by omega)]
    · rw [width_cons,hw,zero_add]
  rw [hu _ le_rfl,hu _ (by omega),width_cons,width_cons,hw,hw,zero_add,zero_add]
  exact window_one hh hp

theorem base_step (hh : 0 < h) (hs : (x :: y :: xs).SortedGE)
    (hx : x%2 = h%2) (hy : y%2 = h%2)
    (ih : (width (bvPairs xs) (h-1),width (bvPairs xs) h) =
      Window 0 (width xs (h-1)) (width xs h)) :
    (width (bvPairs (x::y::xs)) (h-1),width (bvPairs (x::y::xs)) h) =
      Window 0 (width (x::y::xs) (h-1)) (width (x::y::xs) h) := by
  have hxy : y ≤ x := (List.pairwise_cons.mp hs.pairwise).1 _ (by simp)
  have ht := hs.pairwise.tail.sortedGE
  rw [bvPairs]
  by_cases h₁ : h < y
  · have he := congrArg (fun z ↦ (Prod.fst z+1+1,Prod.snd z+1+1)) ih
    rw [← window_step] at he
    split <;> simp only [width_cons,ite_eq_left (show h-1 < y by omega),ite_eq_left h₁,
      ite_eq_left (show h-1 < x by omega),ite_eq_left (show h < x by omega),
      ite_eq_left (show h-1 < y+1 by omega),ite_eq_left (show h < y+1 by omega),
      ite_eq_left (show h-1 < x-1 by omega),ite_eq_left (show h < x-1 by omega)] <;> exact he
  have hz := width_zero ht (le_of_not_gt h₁)
  rw [hz,window_even,Prod.mk.injEq] at ih
  rcases lt_or_eq_of_le (le_of_not_gt h₁) with hl|hl
  · have hw : width xs (h-1) = 0 := width_zero ht (by omega)
    rw [hw] at ih
    change width (bvPairs xs) (h-1) = 0 ∧ width (bvPairs xs) h = 0 at ih
    split
    · next he =>
      simp only [he,width_cons,ite_eq_right (show ¬h-1 < y by omega),ite_eq_right h₁,
        hw,hz,ih.1,ih.2]
      rfl
    · simp only [width_cons,ite_eq_right (show ¬h-1 < y by omega),ite_eq_right h₁,
        ite_eq_right (show ¬h-1 < y+1 by omega),ite_eq_right (show ¬h < y+1 by omega),
        hw,hz,ih.1,ih.2,zero_add]
      exact window_one hh hx
  · subst y
    split
    · next he =>
      subst x
      simp only [width_cons,ite_eq_left (show h-1 < h by omega),lt_self_iff_false,
        ite_false,hz,ih.1,ih.2,add_zero,window_even]
      exact Prod.ext (by dsimp; omega) rfl
    · simp only [width_cons,ite_eq_left (show h-1 < h by omega),lt_self_iff_false,
        ite_false,ite_eq_left (show h-1 < h+1 by omega),ite_eq_left (show h < h+1 by omega),
        ite_eq_left (show h-1 < x-1 by omega),ite_eq_left (show h < x-1 by omega),
        ite_eq_left (show h-1 < x by omega),ite_eq_left (show h < x by omega),
        hz,ih.1,ih.2,add_zero]
      exact (window_two _).symm

theorem base_width {xs : DualPart} (hh : 0 < h) (hs : xs.SortedGE) (hp : ∀ x ∈ xs, 0 < x ∧ x%2 = h%2) :
    (width (bvPairs xs) (h-1),width (bvPairs xs) h) =
      Window 0 (width xs (h-1)) (width xs h) := by
  match xs with
  | [] => rfl
  | [x] =>
    obtain ⟨hx,he⟩ := hp x (by simp)
    exact base_single hh hx he
  | x::y::xs =>
    simp only [List.forall_mem_cons] at hp
    exact base_step hh hs hp.1.2 hp.2.1.2
      (base_width (xs := xs) hh hs.pairwise.tail.tail.sortedGE hp.2.2)

theorem window_head (l r : ℕ) :
    Window 1 (l+1) (r+1) = ((Window 0 l r).1+1,(Window 0 l r).2+1) := by
  unfold Window
  split_ifs <;> apply Prod.ext <;> dsimp <;> omega

theorem head_width (hh : 0 < h) (hs : (x::xs).SortedGE)
    (hp : ∀ v ∈ x::xs, 0 < v ∧ v%2 = h%2) :
    (width ((x+1)::bvPairs xs) (h-1),width ((x+1)::bvPairs xs) h) =
      Window 1 (width (x::xs) (h-1)) (width (x::xs) h) := by
  simp only [List.forall_mem_cons] at hp
  have ih := base_width (xs := xs) hh hs.pairwise.tail.sortedGE hp.2
  rcases lt_trichotomy x h with hx|rfl|hx
  · have hz : width xs (h-1) = 0 := width_zero hs (by omega)
    have ht := width_zero hs hx.le
    simp only [width_cons,ite_eq_right (show ¬h-1<x+1 by omega),
      ite_eq_right (show ¬h<x+1 by omega),ite_eq_right (show ¬h-1<x by omega),
      ite_eq_right hx.not_gt,add_zero,ih,hz,ht]
    rfl
  · have hz := width_zero hs le_rfl
    rw [hz,window_even,Prod.mk.injEq] at ih
    simp only [width_cons,ite_eq_left (show x-1<x+1 by omega),
      ite_eq_left (show x<x+1 by omega),ite_eq_left (show x-1<x by omega),
      lt_self_iff_false,ite_false,add_zero,hz,ih.1,ih.2]
    rw [Window,ite_eq_right (by omega)]
    exact Prod.ext (by dsimp; omega) rfl
  · simp only [width_cons,ite_eq_left (show h-1<x+1 by omega),
      ite_eq_left (show h<x+1 by omega),ite_eq_left (show h-1<x by omega),
      ite_eq_left hx,window_head,← ih]

def bump (γ : RootType) := γ.pairStart 0 - 1

theorem bv_window {γ : RootType} (hi : OrbitInput xs γ)
    (hh : 0 < h) (hp : h%2 = (oddRows γ).toNat) :
    (width (bvCols xs γ) (h-1),width (bvCols xs γ) h) =
      Window (bump γ) (width xs (h-1)) (width xs h) := by
  have hm (x : ℕ) (hx : x ∈ xs) : 0 < x ∧ x%2 = h%2 :=
    ⟨hi.positive x hx,(hi.row_mod x hx).trans hp.symm⟩
  cases γ with
  | C | M => exact base_width hh hi.sorted hm
  | D =>
    cases xs with
    | nil => rfl
    | cons x xs => exact head_width hh hi.sorted hm
  | Bplus | Bminus =>
    cases xs with
    | nil =>
      change h%2 = 0 at hp
      change (width [1] (h-1),width [1] h) = _
      rw [width_cons,width_cons,ite_eq_right (show ¬h-1<1 by omega),
        ite_eq_right (show ¬h<1 by omega)]
      rfl
    | cons x xs => exact head_width hh hi.sorted hm


theorem first_even {xs : DualPart} (hp : ∀ x ∈ xs, 0 < x ∧ x%2 = 0) :
    width (bvPairs xs) 0 = xs.length + xs.length%2 := by
  have hw : width [] 0 = 0 := rfl
  match xs with
  | [] => rfl
  | [x] =>
    obtain ⟨hx,ht⟩ := hp x (by simp)
    rw [bvPairs,ite_eq_left ht,width_cons,width_cons,hw,ite_eq_left (show 0<x-1 by omega)]
    rfl
  | x::y::ys =>
    simp only [List.forall_mem_cons] at hp
    have ih := first_even (xs := ys) hp.2.2
    rw [bvPairs]
    split <;> simp only [width_cons,List.length_cons,ite_eq_left hp.1.1,
      ite_eq_left hp.2.1.1,ite_eq_left (show 0<x-1 by omega),
      ite_eq_left (show 0<y+1 by omega),ih] <;> omega

theorem first_width {γ : RootType} (hi : OrbitInput xs γ)
    (he : oddRows γ = false) :
    width (bvCols xs γ) 0 =
      2*((xs.length + (if fullGroup γ then 0 else 1))/2) + (fullGroup γ).toNat := by
  have hp (x : ℕ) (hx : x ∈ xs) : 0 < x ∧ x%2 = 0 :=
    ⟨hi.positive x hx, by rw [hi.row_mod x hx,he]; rfl⟩
  cases γ with
  | C | D => contradiction
  | M => change width (bvPairs xs) 0 = 2*((xs.length+1)/2)+0
         rw [first_even hp]; omega
  | Bplus | Bminus =>
    change width ((xs.headD 0+1) :: bvPairs xs.tail) 0 = 2*((xs.length+0)/2)+1
    rw [width_cons,ite_eq_left (Nat.succ_pos _),first_even (fun x hx ↦ hp x (List.mem_of_mem_tail hx)),
      List.length_tail]
    omega

theorem no_break {a : ℕ} (hp : ∀ x ∈ xs, x ≠ a+1) :
    width xs a = width xs (a+1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hp
    rw [width_cons,width_cons,ih hp.2]
    split_ifs <;> omega

theorem width_first (hp : ∀ x ∈ xs, 0 < x) : width xs 0 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at hp
    rw [width_cons,List.length_cons,ite_eq_left hp.1,ih hp.2]

end BMSZ.Counting.Symbols
