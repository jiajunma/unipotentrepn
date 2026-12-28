import CombUnipotent.Theory.SiegelSymmetricLine

/-! # A Fischer test at every consecutive pair of symmetric principal minors -/

noncomputable section

namespace BMSZ.Theory.SiegelSymmetric
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)

variable {ι : Type} [Fintype ι]

variable [LinearOrder ι] {p q : Poly (Slot ι)} {χ μ : ι → ℂ}

theorem highest_one : Highest (1 : Poly (Slot ι)) 0 := by
  constructor
  · intro i j
    rw [pderiv_one,pderiv_one]
  · intro r t _
    simp [field]
  intro r
  simp [field]

theorem highest_mul (hp : Highest p χ) (hq : Highest q μ) :
    Highest (p*q) (χ+μ) := by
  constructor
  · intro i j
    rw [pderiv_mul,pderiv_mul,hp.sym i j,hq.sym i j]
  · intro r t he
    rw [field_product,hp.raise _ _ he,hq.raise _ _ he,zero_mul,mul_zero,zero_add]
  intro r
  rw [field_product,hp.weight,hq.weight,smul_mul_assoc,mul_smul_comm,Pi.add_apply,add_smul]

omit [LinearOrder ι] [Fintype ι] in
theorem supported_mul {J : ι → Prop}
    (hp : Supported J p) (hq : Supported J q) : Supported J (p*q) := by
  intro t ht u
  obtain ⟨ha,hb⟩ := hp t ht u
  obtain ⟨hc,hd⟩ := hq t ht u
  rw [pderiv_mul,pderiv_mul,ha,hb,hc,hd,zero_mul,mul_zero,zero_add]
  exact ⟨rfl,rfl⟩

variable {n : ℕ} {φ : ℕ → Poly (Slot (Fin n))}

def head (j : ℕ) (i : Fin n) := i.val < j

theorem lower (j : ℕ) (i k : Fin n) (h : i < k) (hk : head j k) :
    head j i := lt_trans (Fin.lt_def.mp h) hk

structure Minors (φ : ℕ → Poly (Slot (Fin n))) : Prop where
  ne : ∀ j, j ≤ n → φ j ≠ 0
  relative : ∀ j, 0 < j → j ≤ n → Relative (head j) (φ j)

namespace Minors

variable (H : Minors φ)
include H

theorem highest {j : ℕ} {p : Poly (Slot (Fin n))} (hp : Flag φ j p) (hj : j ≤ n) :
    Supported (head j) p ∧ ∃ χ, Highest p χ := by
  induction hp with
  | unit => exact ⟨fun _ _ _ ↦ ⟨pderiv_one,pderiv_one⟩,_,highest_one⟩
  | @mul i j p hi he hp ih =>
    obtain ⟨hs,χ,hχ⟩ := ih (he.trans hj)
    have hr := H.relative _ hi (he.trans hj)
    refine ⟨?_,_,highest_mul (hr.highest (lower i)) hχ⟩
    intro t ht
    exact supported_mul hr.support hs t (fun e ↦ ht (lt_of_lt_of_le e he))

theorem principal : Principal φ n := by
  refine ⟨H.ne,fun j hpos hj p hp ↦ ?_⟩
  obtain ⟨hs,χ,hχ⟩ := H.highest hp hj
  exact principal_line (lower j) (hp.ne (fun i hi ↦ H.ne i (hi.trans hj))) hχ hs
    (H.relative j hpos hj)

theorem positive (i : Fin n) (h : pderiv (diagonal i) (φ (i.val+1)) = φ i.val)
    {p : Poly (Slot (Fin n))} (hp : Flag φ n p) :
    0 < (pairing (pderiv (diagonal i) (φ (i.val+1) * p)) (φ i.val * p)).re := by
  refine test H.principal (Nat.succ_pos i.val) i.isLt h ?_ hp le_rfl
  intro j hj hl
  have hs := (H.relative j hj (Nat.le_trans hl.le i.isLt)).support
  exact (hs i (Nat.not_lt.mpr (Nat.le_of_lt_succ hl)) i).1

end Minors

end BMSZ.Theory.SiegelSymmetric
