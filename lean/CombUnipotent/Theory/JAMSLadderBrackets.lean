import CombUnipotent.Theory.JAMSDualDescent

/-! # Commuting the lowering entries with both compact blocks and the raising entries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ BMSZ.Theory BMSZ.Analysis
open BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Highest
open Finset
open scoped ComplexConjugate

theorem lower_left_apply {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) (i : Fin p) (j : Fin q) (u v : Fin p) (x : V) :
    E (b j) (a i) (E (a u) (a v) x) - E (a u) (a v) (E (b j) (a i) x) = (if i = u then E (b j)
      (a v) x else 0) := by
  have h := he (b j) (a i) (a u) (a v)
  simp only [ha.eq_iff, if_neg (hab v j), sub_zero] at h
  have h0 := congrArg (fun T : Module.End ℂ V ↦ T x) h
  split_ifs at h0 ⊢ <;> simpa only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.zero_apply] using h0

theorem lower_left_entry {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) (i : Fin p) (j : Fin q) (u v : Fin p) :
    E (b j) (a i) * E (a u) (a v) - E (a u) (a v) * E (b j) (a i) = (if i = u then E (b j) (a v)
      else 0) := by
  simpa only [ha.eq_iff, if_neg (hab v j), sub_zero] using he (b j) (a i) (a u) (a v)

theorem lower_lower_entry {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (hab : ∀ i j, a i ≠
    b j) (i : Fin p) (j : Fin q) (u : Fin p) (v : Fin q) :
    E (b j) (a i) * E (b v) (a u) = E (b v) (a u) * E (b j) (a i) := by
  apply sub_eq_zero.mp
  simpa [hab i v, hab u j] using he (b j) (a i) (b v) (a u)

theorem lower_product_bracket {A : Type} [Ring A] (F R G : A) (hc : F * G = G * F) :
    (F * R - R * F) * G = F * (R * G) - R * G * F := by rw [sub_mul, mul_assoc, mul_assoc R F G, hc, mul_assoc R G F]

theorem lower_product_shift {V : Type} [AddCommGroup V] [Module ℂ V] (D F : Module.End ℂ V) (h : F
    * D = (D + 1) * F) (c : ℂ) :
    F * (D - c • 1) = (D + 1 - c • 1) * F := by rw [mul_sub, sub_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

theorem lower_raise_entry {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hb : Function.Injective b) (i : Fin p) (j : Fin q) (u : Fin p) (v : Fin
    q) :
    E (b j) (a i) * E (a u) (b v) - E (a u) (b v) * E (b j) (a i) = (if i = u then E (b j) (b v)
      else 0) - (if v = j then E (a u) (a i) else 0) := by
  simpa only [ha.eq_iff, hb.eq_iff] using he (b j) (a i) (a u) (b v)

theorem lower_right_apply {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (hb :
    Function.Injective b) (hab : ∀ i j, a i ≠ b j) (i : Fin p) (j : Fin q) (u v : Fin q) (x : V) :
    E (b j) (a i) (E (b u) (b v) x) - E (b u) (b v) (E (b j) (a i) x) = -(if v = j then E (b u)
      (a i) x else 0) := by
  have h := he (b j) (a i) (b u) (b v)
  simp only [hb.eq_iff, if_neg (hab i u), zero_sub] at h
  have h0 := congrArg (fun T : Module.End ℂ V ↦ T x) h
  split_ifs at h0 ⊢ <;> simpa only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.zero_apply] using h0

theorem lower_right_entry {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (hb :
    Function.Injective b) (hab : ∀ i j, a i ≠ b j) (i : Fin p) (j : Fin q) (u v : Fin q) :
    E (b j) (a i) * E (b u) (b v) - E (b u) (b v) * E (b j) (a i) = -(if v = j then E (b u) (a
      i) else 0) := by simpa only [hb.eq_iff, if_neg (hab i u), zero_sub] using he (b j) (a i) (b u) (b v)

theorem lower_trace_apply {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) (i : Fin p) (j : Fin q) (x : V) :
    E (b j) (a i) (blockSum E a x) = blockSum E a (E (b j) (a i) x) + E (b j) (a i) x := by
  have h := congrArg (fun T : Module.End ℂ V ↦ T x) (block_lowers E he a b ha hab i j)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply] at h
  rw [← neg_sub, neg_inj] at h
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h

theorem lower_trace_entry {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) (i : Fin p) (j : Fin q) :
    E (b j) (a i) * blockSum E a = (blockSum E a + 1) * E (b j) (a i) := by
  rw [add_mul, one_mul]
  have h : blockSum E a * E (b j) (a i) - E (b j) (a i) * blockSum E a = -E (b j) (a i) :=
    block_lowers E he a b ha hab i j
  rw [← neg_sub, neg_inj] at h
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h

theorem raise_trace_entry {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hab : ∀ i j, a i ≠ b j) (i : Fin p) (j : Fin q) :
    blockSum E a * E (a i) (b j) = E (a i) (b j) * (blockSum E a + 1) := by
  have h := block_raises E he a b ha hab i j
  rw [mul_add, mul_one, add_comm]
  exact sub_eq_iff_eq_add.mp h

theorem lower_raise_apply {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Fin n → Fin n →
    Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin n} (he : Relations E) (ha :
    Function.Injective a) (hb : Function.Injective b) (i : Fin p) (j : Fin q) (u : Fin p) (v : Fin
    q) (x : V) :
    E (b j) (a i) (E (a u) (b v) x) - E (a u) (b v) (E (b j) (a i) x) = (if i = u then E (b j)
      (b v) x else 0) - (if v = j then E (a u) (a i) x else 0) := by
  have h := he (b j) (a i) (a u) (b v)
  simp only [ha.eq_iff, hb.eq_iff] at h
  have h0 := congrArg (fun T : Module.End ℂ V => T x) h
  split_ifs at h0 ⊢ <;> simpa only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.zero_apply] using h0

end BMSZ.Theory.Paper.JAMS.Minimal
