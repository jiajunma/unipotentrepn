import CombUnipotent.MYD.Quasi

/-! # Distinct positive lengths of equal distinguished pairs -/

namespace DualPart
open BMSZ.Orbit

namespace PairSupport

/-- Adjacent disjoint pairs starting at the first row. A run of repeated
equal pairs contributes its common length only once. -/
def ties : DualPart → Finset ℕ
  | [] | [_] => ∅
  | x :: y :: dp => if x = y then insert x (ties dp) else ties dp

variable {dp : DualPart} {x y z : ℕ} {γ : RootType}

theorem mem_ties (dp : DualPart) (z : ℕ) :
    z ∈ ties dp ↔ ∃ k : ℕ, dp[2*k]? = some z ∧ dp[2*k+1]? = some z := by
  match dp with
  | [] => simp [ties]
  | [x] => simp [ties]
  | x :: y :: dp =>
    rw [ties]
    constructor
    · intro h
      rcases show (x = y ∧ z = x) ∨ z ∈ ties dp by
        split at h <;> simp_all with ⟨rfl,rfl⟩ | hm
      · exact ⟨0,rfl,rfl⟩
      · obtain ⟨k,hk,hk'⟩ := (mem_ties dp z).mp hm
        exact ⟨k+1,by simpa [Nat.mul_add] using hk,by simpa [Nat.mul_add] using hk'⟩
    · rintro ⟨_|k,hk,hk'⟩
      · simp at hk hk'
        simp [hk,hk']
      · simp [Nat.mul_add] at hk hk'
        have hm := (mem_ties dp z).mpr ⟨k,hk,hk'⟩
        split <;> simp [hm]

private theorem in_rows (hz : z ∈ ties dp) : z ∈ dp := by
  obtain ⟨k,he,_⟩ := (mem_ties dp z).mp hz
  exact List.mem_of_getElem? he

private theorem first_hit (h : OrbitInput (x :: y :: dp) γ) (hz : x ≤ z) :
    z ∈ ties (x :: y :: dp) ↔ x = z ∧ y = z := by
  constructor
  · intro hm
    rw [ties] at hm
    by_cases he : x = y
    · rw [ite_eq_left he,Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact ⟨rfl,he.symm⟩
      have hle : z ≤ y := (List.pairwise_cons.mp h.tail.sorted.pairwise).1 z (in_rows hm)
      omega
    · rw [ite_eq_right he] at hm
      have hle : z ≤ y := (List.pairwise_cons.mp h.tail.sorted.pairwise).1 z (in_rows hm)
      have := h.head_ge
      omega
  · rintro ⟨rfl,rfl⟩
    simp [ties]

/-- At the top of a run of three equal rows a new truncation cannot
increase the maximal number of terms. -/
def factor (dp : DualPart) : ℕ := if first dp ∈ ties dp.tail then 1 else 2

theorem factor_pair (h : OrbitInput (x :: y :: dp) γ) :
    factor (x :: y :: dp) = if x = y ∧ y = first dp then 1 else 2 := by
  rw [factor,first_cons,List.tail_cons]
  cases dp with
  | nil => simp [ties,h.tail.head_pos.ne']
  | cons z dp =>
    simp only [first_hit h.tail h.head_ge,first_cons]
    by_cases he : x = y
    · subst y; simp [eq_comm]
    · simp [he, Ne.symm he]

/-- Two choices per distinct length, without any enumeration of paintings. -/
def power (dp : DualPart) : ℕ := 2 ^ (ties dp).card

theorem power_step (h : OrbitInput (x :: dp) γ) :
    power (x :: dp) =
      if x = first dp then factor dp * power dp.tail else power dp.tail := by
  cases dp with
  | nil => simp [power,ties,h.head_pos.ne']
  | cons y dp =>
    rw [first_cons,List.tail_cons,power,ties]
    by_cases he : x = y
    · subst y
      simp only [↓reduceIte,factor,first_cons,List.tail_cons,power]
      by_cases hm : x ∈ ties dp
      · simp only [hm,↓reduceIte,Finset.insert_eq_of_mem hm,one_mul]
      · simp only [hm,↓reduceIte,Finset.card_insert_of_notMem hm,pow_succ,mul_comm]
    · rw [ite_eq_right he,ite_eq_right he]; rfl

end PairSupport

/-- The distinct lengths of the positive equal pairs tested by Definition 4.8
on a regular partition. In type B the two labels test the same pairs. -/
def tieLengths (dp : DualPart) (γ : RootType) : Finset ℕ :=
  PairSupport.ties (if γ = .C ∨ γ = .M then dp else dp.tail)

variable {dp : DualPart} {γ : RootType} {z : ℕ}

theorem mem_tieLengths (h : OrbitInput dp γ) :
    z ∈ tieLengths dp γ ↔ 0 < z ∧ ∃ k, row dp (γ.pairStart k) = z ∧
      row dp (γ.pairStart k + 1) = z := by
  have hh (i : ℕ) : dp[i]? = some z ↔ 0 < z ∧ dp.getD i 0 = z := by
    rw [List.getD_eq_getElem?_getD]
    cases he : dp[i]? with
    | none => simp; omega
    | some a =>
      have hp : 0 < a := h.positive a (List.mem_of_getElem? he)
      simp; omega
  rw [tieLengths,PairSupport.mem_ties]
  cases γ <;>
    simp only [RootType.pairStart,reduceCtorEq,or_self,or_true,true_or,↓reduceIte,
      row,h.regular,List.getElem?_tail,Nat.add_sub_cancel,hh] <;> grind

theorem quasi_iff_tieLengths_empty (h : OrbitInput dp γ) :
    Quasi dp γ ↔ tieLengths dp γ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro hq z hz
    obtain ⟨hp,k,he,he'⟩ := (mem_tieLengths h).mp hz
    exact hp.ne' (he.symm.trans (hq k (he.trans he'.symm)))
  · intro hn k he
    by_contra hz
    exact hn _ ((mem_tieLengths h).mpr ⟨Nat.pos_of_ne_zero hz,k,rfl,he.symm⟩)

end DualPart
