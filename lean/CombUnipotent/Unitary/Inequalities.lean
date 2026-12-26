import CombUnipotent.Unitary.Profile

/-! # Two bounds on the inertia after inserting a pair of columns -/

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

variable {k : ℕ} {E F G : SYD} {a b c : Signs} {bs : DualPart}

theorem two_bound (E : SYD) :
    sig E ≤ addPair (sig E.tail.tail) (rows E) := by
  cases E with
  | nil => exact le_rfl
  | cons a E =>
    cases E with
    | nil => constructor <;> simp [rows,fc,sig,addPair]
    | cons b E =>
      rw [sig_pair]
      constructor <;> simp only [List.tail_cons,rows,addPair] <;> omega

theorem rows_drop (E : SYD) (j : ℕ) : rows (E.drop j) ≤ rows E := by
  induction j generalizing E with
  | zero => rfl
  | succ j ih =>
    cases E with
    | nil => simp
    | cons a E =>
      rw [List.drop_succ_cons,rows]
      exact (ih E).trans (Nat.le_add_left _ _)

theorem two_shift (E : SYD) (j : ℕ) (hr : rows E ≤ k) :
    powers E j ≤ addPair (powers E (j+2)) k := by
  have he : (E.drop j).tail.tail = E.drop (j+2) := by
    simp only [← List.drop_one,List.drop_drop,add_assoc]
  have hb := two_bound (E.drop j)
  rw [he] at hb
  exact hb.trans ⟨Nat.add_le_add_left ((rows_drop E j).trans hr) _,
    Nat.add_le_add_left ((rows_drop E j).trans hr) _⟩

theorem new_bound (h : a.1 + a.2 + rows E = k) (j : ℕ) :
    powers ((0,0) :: a :: E) j ≤ addPair (powers E j) k := by
  cases j with
  | zero => exact (Extends.new E a h).signature.le
  | succ j =>
    cases j with
    | zero =>
      rw [powers_succ,powers_succ E,powers_zero,powers_zero,List.tail_cons]
      have he := fc_total E
      rw [sig,signature_diff E]
      constructor <;> simp only [addPair,Prod.fst_add,Prod.snd_add] <;> omega
    | succ j =>
      rw [powers_succ,List.tail_cons,powers_succ,List.tail_cons]
      exact two_shift E j (by omega)

theorem Extends.upper (h : Extends k E F) (j : ℕ) :
    powers F j ≤ addPair (powers E j) k := by
  induction h generalizing j with
  | new E a h => exact new_bound h j
  | split E b c hs h =>
    cases j with
    | zero => exact (Extends.split E b c hs h).signature.le
    | succ j => exact new_bound h j
  | @strip E F a hr t ih =>
    cases j with
    | zero => exact (Extends.strip a hr t).signature.le
    | succ j => exact ih j

theorem Extends.long (h : Extends k E F) (j : ℕ) :
    powers F (j+2) ≤ powers E j := by
  induction h generalizing j with
  | new E a h =>
    rw [powers_succ,List.tail_cons,powers_succ,List.tail_cons]
  | split E b c hs h =>
    rw [powers_succ,List.tail_cons,powers_succ,List.tail_cons]
    cases j with
    | zero =>
      constructor <;> simp only [powers_zero,sig,Prod.fst_add,Prod.snd_add] <;> omega
    | succ j => rw [powers_succ,powers_succ,List.tail_cons,List.tail_cons]
  | @strip E F a hr t ih =>
    cases j with
    | succ j => exact ih j
    | zero =>
      rw [powers_succ,List.tail_cons,powers_succ,powers_zero,powers_zero]
      have hm := t.signature
      rw [signature_diff F,t.first_unchanged hr.le] at hm
      have he := fc_total E
      simp only [addPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at hm
      constructor <;> simp only [sig] <;> omega

def Bound (bs : DualPart) (E F : SYD) : Prop :=
  ∀ i j, powers F (2*i+j) ≤ addPair (powers E j) (ranks bs i)

theorem support_bound (h : F ∈ support E bs) : Bound bs E F := by
  induction bs generalizing F with
  | nil =>
    rw [mem_singleton.mp h]
    intro i j
    induction i with
    | zero => simp [addPair,ranks]
    | succ i ih =>
      have h₁ : powers E (2*i+j+2) ≤ powers E (2*i+j) := by
        rw [powers,powers,← List.drop_drop]
        generalize E.drop (2*i+j) = G
        have hr := signature_diff G
        rw [signature_diff G.tail] at hr
        rw [hr]
        rw [show G.drop 2 = G.tail.tail by simp only [← List.drop_one,List.drop_drop]]
        constructor <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega
      rw [show 2*(i+1)+j = 2*i+j+2 by omega]
      apply h₁.trans
      simpa only [ranks,List.drop_nil] using ih
  | cons k bs ih =>
    obtain ⟨G,hG,t⟩ := support_step.mp h
    intro i j
    cases i with
    | zero =>
      have hn := ih hG 0 j
      rw [mul_zero,zero_add,ranks_zero] at hn
      rw [mul_zero,zero_add,ranks_zero,List.sum_cons]
      apply (t.upper j).trans
      obtain ⟨ha,hb⟩ := hn
      simp only [addPair] at ha hb
      constructor <;> simp only [addPair] <;> omega
    | succ i =>
      rw [show 2*(i+1)+j = 2*i+j+2 by omega]
      exact (t.long _).trans (ih hG i j)

end BMSZ.TypeA.Induction
