import CombUnipotent.Theory.Packet

/-! # The least degree for a stabilizer, independently of the geometric cutoff -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit

open Finset

/-- Padded entries after the last occupied column. -/
def width (p : Pair) := max (p.1.rowLen 0) (p.2.rowLen 0)

theorem pad (b : Board) (p : Pair) (n : ℕ) (h : 2 * width p ≤ n) :
    b.score p n = -(((n + b.full.toNat) / 2 : ℕ) : ℤ) := by
  rw [Board.score,flat_padded b (show FitsIn p (width p) from
    ⟨le_max_left _ _, le_max_right _ _⟩) h]
  cases b.full <;> simp
  split_ifs <;> omega

theorem pad_min (b : Board) (p : Pair) (n : ℕ) (h : 2 * width p ≤ n)
    (i : ℕ) (hi : i ≤ n) : b.score p n ≤ b.score p i := by
  rw [pad b p n h,Board.score]
  cases b.full <;> simp
  · omega
  · split_ifs <;> omega

theorem step (b : Board) (p : Pair) (n : ℕ) (h : 2 * width p ≤ n) :
    twice (range (n + 1)) (b.score p) = twice (range n) (b.score p) +
      2 * n * b.score p n := by
  have e (i : ℕ) (hi : i ∈ range n) : min (b.score p i) (b.score p n) = b.score p n :=
    min_eq_right (pad_min b p n h i (mem_range.mp hi).le)
  have f : ∑ i ∈ range n, min (b.score p n) (b.score p i) = n * b.score p n := by
    rw [sum_congr rfl (fun i hi ↦ (min_comm _ _).trans (e i hi)),sum_const,
      card_range,nsmul_eq_mul]
  unfold twice
  rw [sum_range_succ,sum_range_succ,sum_range_succ,f,min_self]
  simp_rw [sum_range_succ]
  rw [sum_add_distrib,sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]
  ring

theorem stable (b : Board) (p q : Pair) (m n : ℕ)
    (hp : 2 * width p ≤ m) (hq : 2 * width q ≤ m) (hn : m ≤ n) :
    gap b p q n = gap b p q m := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [← ih,gap,gap,step b q n (hq.trans h),step b p n (hp.trans h),
      pad b p n (hp.trans h),pad b q n (hq.trans h),add_sub_add_right_eq_sub]

/-- Twice the symbol degree, with the empty symbol of the same defect subtracted.
The right row has one extra entry in defect one. -/
def degree (b : Board) (p : Pair) :=
  gap b (⊥,⊥) p (2 * width p + b.full.toNat)

theorem degree_eq (b : Board) (p : Pair) (n : ℕ) (hn : 2 * width p ≤ n) :
    gap b (⊥,⊥) p n = degree b p := by
  have h0 : width (⊥,⊥) = 0 := by simp [width,empty_len]
  unfold degree
  exact (stable b _ p (2 * width p) n (by rw [h0]; omega) le_rfl hn).trans
    (stable b _ p (2 * width p) _ (by rw [h0]; omega) le_rfl (by omega)).symm

theorem gap_eq (b : Board) (p q : Pair) (n : ℕ)
    (hp : 2 * width p ≤ n) (hq : 2 * width q ≤ n) :
    gap b p q n = degree b q - degree b p := by
  rw [← degree_eq b p n hp,← degree_eq b q n hq,gap_add b (⊥,⊥) p q,add_sub_cancel_left]

theorem degree_swap {b : Board} (hb : b.full = false) (p : Pair) :
    degree b p.swap = degree b p := by
  let n := 2 * (p.1.rowLen 0 + p.2.rowLen 0)
  have hs : 2 * width p.swap ≤ n := by simp [width,n]
  have ht : 2 * width p ≤ n := by unfold width n; omega
  rw [← degree_eq b _ n hs,← degree_eq b _ n ht,gap,gap,twice_swap hb p n le_rfl]

/-- The initial signed factor and the symmetric-group blocks of the stabilizer. -/
def floor (c : Component) : ℤ :=
  degree c.b (seed c.b) + target (factors c.rows) (halves c.rows 0)

theorem floor_iff (c : Component) (p : Pair) : c.test p ↔ degree c.b p = floor c := by
  let n := 2 * max (width (seed c.b)) (width p)
  constructor
  · rintro ⟨m,hm⟩
    have h := hm (max n m) (le_max_right _ _)
    rw [gap_eq _ _ _ _ (by unfold n; omega) (by unfold n; omega)] at h
    unfold floor
    omega
  · intro he
    refine ⟨n,fun m hm ↦ ?_⟩
    rw [gap_eq _ _ _ _ (by unfold n at hm; omega) (by unfold n at hm; omega),he,floor,
      add_sub_cancel_left]

theorem walk_bound (c : Component) (p : Pair) (h : c.S.mult p.1 p.2 ≠ 0) :
    floor c ≤ degree c.b p := by
  let x := Walk.indices c.b (factors c.rows) (halves c.rows 0) p ⟨0,Nat.pos_of_ne_zero h⟩
  obtain ⟨n,hn⟩ := x.bound
  let m := n + 2 * width (seed c.b) + 2 * width p
  have he := hn m (by unfold m; omega)
  rw [gap_eq _ _ _ _ (by unfold m; omega) (by unfold m; omega)] at he
  unfold floor
  omega

theorem direct_bound (c : Component) (p : Pair) (h : c.direct p ≠ 0) :
    floor c ≤ degree c.b p := by
  rw [Component.direct_eq] at h
  by_cases he : c.S.mult p.1 p.2 = 0
  · rw [he,zero_add] at h
    split at h
    · next hf => exact (walk_bound c p.swap h).trans_eq (degree_swap hf.1 p)
    · contradiction
  exact walk_bound c p he

variable (P : Packet)

/-- Twice the threshold for the product of the two integral Weyl groups. -/
def threshold := floor (Bpart P.xs P.s) + floor (Gpart P.xs P.s)

/-- Doubled degree *before* the final tensor by sign. -/
def score (p q : Pair) :=
  degree (Bpart P.xs P.s).b p + degree (Gpart P.xs P.s).b q

theorem positive (l : P.L) (p q : Pair) (a b : Branch)
    (he : P.code l = name P.xs P.s p q a b) (hw : weight P.res P.φ l ≠ 0) :
    threshold P ≤ score P p q ∧ (Match P.xs P.s p q ↔ score P p q = threshold P) := by
  have ⟨hp,hq⟩ := P.coordinates.ranks P.res he
  let T := P.coordinates.catalogue P.res P.orbit P.i
  have hu := (T.embeds l p q a b hp hq he).le
  rw [Test.mult_prod,whole_mult,whole_mult] at hu
  have hv := lt_of_lt_of_le (Nat.pos_of_ne_zero hw) hu
  have hx := direct_bound _ _ (left_ne_zero_of_mul hv.ne')
  have hy := direct_bound _ _ (right_ne_zero_of_mul hv.ne')
  refine ⟨add_le_add hx hy,?_⟩
  rw [Match,floor_iff,floor_iff,score,threshold]
  omega

theorem attained :
    ∃ l p q a b, P.code l = name P.xs P.s p q a b ∧
      weight P.res P.φ l ≠ 0 ∧ score P p q = threshold P := by
  obtain ⟨v,_,_⟩ := special_direct P.orbit P.i
  obtain ⟨p,q,hj,_,_⟩ := v.prop
  obtain ⟨hp,hq,hm⟩ := joint_pos (hj ▸ one_ne_zero)
  let T := P.coordinates.catalogue P.res P.orbit P.i
  obtain ⟨l,hl⟩ := T.toLabel p q P.i (goodBranch (good P.xs P.s)) hp hq
  have hc : T.code l = encode P.xs P.s P.i (p,q) := hl
  have hw : weight P.res P.φ l ≠ 0 := by
    rw [T.weight_eq _ _ _ hl hj,ite_eq_left hc]
    exact one_ne_zero
  exact ⟨l,p,q,_,_,hl,hw,(positive P l _ _ _ _ hl hw).2.mp hm⟩

end BMSZ.Theory.Packet.Source
