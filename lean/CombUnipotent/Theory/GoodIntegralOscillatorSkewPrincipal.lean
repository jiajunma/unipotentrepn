import CombUnipotent.Theory.GoodIntegralOscillatorSkewProducts

/-! # The Fischer test on determinant relative invariants of skew matrices -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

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
  exact (hs (i,false) (Nat.not_lt.mpr (Nat.le_of_lt_succ hl)) (i,true)).1

end Minors
end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
