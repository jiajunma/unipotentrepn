import CombUnipotent.Orbit.PrimitiveRank
import CombUnipotent.Classical.Models

/-!
# Reading signed row counts from a real nilpotent operator

The sum of the row signatures in (9.9) is derived by induction on the
length, through the full forms of even degree. No compatibility of the
operator with the Cartan involution is assumed.
-/

noncomputable section

namespace BMSZ.Orbit.RealElement

open Module LinearMap ClassicalSpace SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {X : Module.End ℂ V} (h : RealElement C X)

theorem total_zero : h.total 0 = C.gradingSignature := by
  have hp : (h.form 0).Definite 1 (Module.End.eigenspace C.S 1) := by
    intro x hx hn
    rw [Hermitian.val,h.form_apply,primitive_zero,C.H_of_mem_positive hx,one_mul]
    exact C.h_pos hn
  have hn : (h.form 0).Definite (-1) (Module.End.eigenspace C.S (-1)) := by
    intro x hx he
    rw [Hermitian.val,h.form_apply,primitive_zero,C.H_of_mem_negative hx,Complex.neg_re,
      neg_one_mul,neg_neg]
    exact C.h_pos he
  have hp' : C.gradingSignature.1 ≤ (h.total 0).1 := hp.bound le_top
  have hn' : C.gradingSignature.2 ≤ (h.total 0).2 := hn.bound le_top
  have hd := C.gradingSignature_sum
  have ht := h.total_size 0
  rw [rank_zero] at ht
  exact Prod.ext (by omega) (by omega)

def readFrom (h : RealElement C X) : ℕ → ℕ → SYD
  | _,0 => []
  | n,l+1 => h.pair n :: h.readFrom (n+1) l

def read (h : RealElement C X) (l : ℕ) : SYD := h.readFrom 0 l

theorem vanishing {i : ℕ} (he : X^i = 0) : h.total i = (0,0) ∧ h.pair i = (0,0) := by
  have hd := h.total_size i
  have ha := h.pair_size i
  rw [powerRank,he,range_zero,finrank_bot] at hd
  unfold column at ha
  rw [he,range_zero,inf_bot_eq,finrank_bot] at ha
  exact ⟨Prod.ext (by dsimp; omega) (by dsimp; omega),
    Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

theorem readFrom_value {n l : ℕ} (he : X^(n+l) = 0) (j : ℕ) :
    value (h.readFrom n l) j = h.pair (n+j) := by
  induction l generalizing n j with
  | zero =>
    rw [readFrom,(h.vanishing (pow_eq_zero_of_le (by omega : n+0 ≤ n+j) he)).2]
    simp [value,List.getD]
  | succ l ih =>
    cases j with
    | zero => simp [readFrom]
    | succ j =>
      rw [readFrom,value_succ,List.tail_cons,ih (by rwa [show n+1+l = n+(l+1) by omega]),
        show n+1+j = n+j.succ by omega]

theorem read_value {l : ℕ} (he : X^l = 0) (j : ℕ) :
    value (h.read l) j = h.pair j := by
  simpa [read] using h.readFrom_value (n := 0) (l := l) (by simpa using he) j

theorem read_rows {n l : ℕ} (he : X^(n+l) = 0) :
    rows (h.readFrom n l) = column X n := by
  induction l generalizing n with
  | zero => rw [readFrom,rows,column,show X^n = 0 from he,range_zero,inf_bot_eq,finrank_bot]
  | succ l ih =>
    rw [readFrom,rows,ih (by rwa [show n+1+l = n+(l+1) by omega])]
    exact h.pair_size _

omit [FiniteDimensional ℂ V] in
theorem column_step (E : SYD) (n : ℕ) :
    (cols E).getD n 0 = (value E n).1 + (value E n).2 + (cols E).getD (n+1) 0 := by
  induction n generalizing E with
  | zero => rw [← first,← second,first_cols,second_cols,rows_split]; rfl
  | succ n ih =>
    cases E with
    | nil => simp [value,cols,List.getD]
    | cons a E => exact ih E

theorem read_columns {l : ℕ} (he : X^l = 0) :
    HasColumns X (cols (h.read l)) := by
  have hr (n : ℕ) : (cols (h.read l)).getD n 0 = column X n := by
    induction n with
    | zero => rw [← first,first_cols,read,h.read_rows (by simpa using he)]
    | succ n ih =>
      have hp := column_step (h.read l) n
      rw [h.read_value he,ih] at hp
      have hs := h.pair_size n
      omega
  intro i
  let m := max l (cols (h.read l)).length
  by_cases hi : i ≤ m
  · induction hi using Nat.decreasingInduction with
    | self =>
      rw [powerRank,pow_eq_zero_of_le (le_max_left _ _) he,range_zero,finrank_bot,
        List.drop_eq_nil_of_le (le_max_right _ _),List.sum_nil]
    | of_succ i _ ih => rw [rank_step,drop_step,hr,ih]
  · rw [powerRank,pow_eq_zero_of_le (by unfold m at hi; omega : l ≤ i) he,range_zero,
      finrank_bot,List.drop_eq_nil_of_le (by unfold m at hi; omega),List.sum_nil]

theorem readFrom_sig {n l : ℕ} (he : X^(n+l) = 0) :
    sig (h.readFrom n l) = h.total n := by
  match l with
  | 0 => rw [readFrom,(h.vanishing (show X^n = 0 from he)).1]; rfl
  | 1 =>
    have ht := h.total_step n
    have hz := (h.vanishing (pow_eq_zero_of_le (by omega : n+1 ≤ n+2) he)).1
    rw [hz,column,he,range_zero,inf_bot_eq,finrank_bot] at ht
    rw [ht]
    simp [readFrom,sig,fc,eqPair,Prod.ext_iff]
  | l+2 =>
    have he' : X^(n+1+1+l) = 0 := by rwa [show n+1+1+l = n+(l+2) by omega]
    have ht := h.read_rows he'
    have hi := readFrom_sig (n := n+1+1) (l := l) he'
    have hp := h.pair_size (n+1)
    rw [readFrom,readFrom,sig_pair,ht,hi,h.total_step n]
    change (h.pair (n+1)).1 + (h.pair (n+1)).2 + column X (n+2) = column X (n+1) at hp
    simp only [show n+1+1 = n+2 by rfl,eqPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    omega

theorem read_signature {l : ℕ} (he : X^l = 0) :
    sig (h.read l) = C.gradingSignature := by
  rw [read,h.readFrom_sig (by simpa using he),h.total_zero]

theorem read_inertia {l : ℕ} (he : X^l = 0) :
    HasRows C X (h.read l) := by
  intro n
  rw [h.read_value he]
  exact h.inertia n

end BMSZ.Orbit.RealElement
