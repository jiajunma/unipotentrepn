import CombUnipotent.Unitary.Profile

/-! # Even-length signed rows and opposition of the unitary nilpotent orbit -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

/-- With the initial flag false this interchanges the multiplicities
of signs in every even row length. The other flag starts one step later. -/
def alternate (change : Bool) : SYD → SYD
  | [] => []
  | a :: E => (if change then a.swap else a) :: alternate (!change) E

def oppose := alternate false

theorem alternate_twice (b : Bool) (E : SYD) : alternate b (alternate b E) = E := by
  induction E generalizing b with
  | nil => rfl
  | cons a E ih => cases b <;> simp [alternate,ih]

theorem alternate_tail (b : Bool) (E : SYD) :
    (alternate b E).tail = alternate (!b) E.tail := by cases E <;> rfl

theorem alternate_rows (b : Bool) (E : SYD) : rows (alternate b E) = rows E := by
  induction E generalizing b with
  | nil => rfl
  | cons a E ih => cases b <;> simp [alternate,rows,ih,Nat.add_comm]

theorem alternate_cols (b : Bool) (E : SYD) : cols (alternate b E) = cols E := by
  induction E generalizing b with
  | nil => rfl
  | cons a E ih =>
    change rows (alternate b (a::E)) :: cols (alternate (!b) E) = _
    rw [alternate_rows,ih]
    rfl

theorem alternate_sig (b : Bool) (E : SYD) :
    sig (alternate b E) = if b then (sig E).swap else sig E := by
  match E with
  | [] => cases b <;> rfl
  | [a] => cases b <;> rfl
  | a :: c :: E =>
    have ih := alternate_sig b E
    cases b <;> simp only [alternate,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ite_false,ite_true,sig_pair,alternate_rows,ih,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk,
      Prod.mk.injEq]
    omega

theorem alternate_powers (b : Bool) (E : SYD) (j : ℕ) :
    powers (alternate b E) j = if b = (j % 2 == 0) then (powers E j).swap else powers E j := by
  induction j generalizing b E with
  | zero => simp [alternate_sig]
  | succ j ih =>
    rw [powers_succ,powers_succ E,alternate_tail,ih]
    have h : (j+1)%2 = 0 ↔ j%2 ≠ 0 := by omega
    cases b <;> simp [h]

theorem oppose_powers (E : SYD) (j : ℕ) :
    powers (oppose E) j = if j%2 = 0 then powers E j else (powers E j).swap := by
  rw [oppose,alternate_powers]
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with h|h <;> simp [h]


@[simp] theorem oppose_sig (E : SYD) : sig (oppose E) = sig E := alternate_sig false E
@[simp] theorem oppose_cols (E : SYD) : cols (oppose E) = cols E := alternate_cols false E
@[simp] theorem oppose_twice (E : SYD) : oppose (oppose E) = E := alternate_twice false E

theorem oppose_fixed (E : SYD) :
    oppose E = E ↔ ∀ i, (E.value (2*i+1)).1 = (E.value (2*i+1)).2 := by
  match E with
  | [] => simp [oppose,alternate,value,List.getD]
  | [a] => simp [oppose,alternate,value]
  | a :: b :: E =>
    change a :: b.swap :: oppose E = a :: b :: E ↔ _
    rw [List.cons.injEq,List.cons.injEq,oppose_fixed E]
    have h (j : ℕ) : value (a::b::E) (2*(j+1)+1) = value E (2*j+1) := by
      rw [show 2*(j+1)+1 = 2*j+1+1+1 by omega,value_succ,value_succ]
      rfl
    constructor
    · rintro ⟨_,he,ht⟩ (_|j)
      · exact (congrArg Prod.fst he).symm
      rw [h]
      exact ht j
    · intro ht
      refine ⟨rfl,Prod.ext (ht 0).symm (ht 0),fun i ↦ ?_⟩
      simpa only [h] using ht (i+1)

end BMSZ.TypeA.Induction
