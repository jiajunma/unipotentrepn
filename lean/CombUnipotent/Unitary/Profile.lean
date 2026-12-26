import CombUnipotent.Unitary.Erase

/-! # Signed powers of a Young diagram and recovery of each row multiplicity -/

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

variable {k : ℕ} {E F G : SYD} {a b c : Signs} {bs : DualPart}

/-- Inertia of the j-th power form in the signed string normal form. -/
def powers (E : SYD) (j : ℕ) := sig (E.drop j)

@[simp] theorem powers_zero (E : SYD) : powers E 0 = sig E := rfl

theorem powers_succ (E : SYD) (j : ℕ) : powers E (j+1) = powers E.tail j := by
  cases E <;> simp [powers]

theorem drop_columns (E : SYD) (j : ℕ) : cols (E.drop j) = E.cols.drop j := by
  induction j generalizing E with
  | zero => rfl
  | succ j ih =>
    cases E with
    | nil => simp [cols]
    | cons a E => simpa only [List.drop_succ_cons,cols] using ih E

theorem powers_total (E : SYD) (j : ℕ) :
    (powers E j).1 + (powers E j).2 = ranks E.cols j := by
  simp only [powers,sig_total,drop_columns]
  rfl

theorem signature_diff (E : SYD) : sig E = sig E.tail + fc E := by
  cases E with
  | nil => rfl
  | cons a E =>
    simp only [sig,fc,List.tail_cons,Prod.ext_iff,Prod.fst_add,Prod.snd_add]; omega

theorem first_of_powers (h : ∀ j, powers E j = powers F j) : fc E = fc F := by
  have he := h 0
  have ht := h 1
  rw [powers_zero,powers_zero,signature_diff,signature_diff F] at he
  rw [powers_succ,powers_succ,powers_zero,powers_zero] at ht
  rw [ht] at he
  exact add_left_cancel he

theorem powers_ext (hc : E.cols = F.cols) (h : ∀ j, powers E j = powers F j) : E = F := by
  induction E generalizing F with
  | nil => cases F <;> simp_all [cols]
  | cons a E ih =>
    cases F with
    | nil => simp [cols] at hc
    | cons b F =>
      have he := first_of_powers h
      have ht := ih (List.cons.inj hc).2 fun j ↦ by
        simpa only [powers_succ,List.tail_cons] using h (j+1)
      subst F
      simp only [fc,Prod.mk.injEq] at he
      congr 1
      ext <;> omega

end BMSZ.TypeA.Induction
