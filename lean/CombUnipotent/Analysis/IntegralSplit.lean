import CombUnipotent.Analysis.IntegralTenth
import CombUnipotent.Analysis.ActualMarginsSplit

/-! # From good descent in §10.1 to the actual split in §7.3 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

variable {s : Kind} {xs : DualPart} {p q : Signs} {v w x : MarkedCycle}
open RootDensity ActualMargins

/-- Orbit and real-form data at the start of §10.2. -/
structure Setup (s : Kind) (xs : DualPart) (q : Signs) : Prop where
  good : Good s xs (q.1 + q.2)
  part : Partition (orthogonal s) xs
  size : 2 ≤ xs.sum
  parity : xs.sum % 2 = if s = .B then 1 else 0
  src : Valid s.dual q.1 q.2

theorem valid_iff :
    Valid s p.1 p.2 ↔ RowOK s p ∧ (p.1 + p.2) % 2 = (if s = .B then 1 else 0) := by
  cases s <;> simp [Valid,RowOK,oddFree,quaternionic,bothEven] <;> omega

namespace Setup
variable (h : Setup s xs q)
include h

theorem star_even (hq : quaternionic s) : xs.sum % 2 = 0 := by
  rw [h.parity]
  cases s <;> simp_all [quaternionic]

theorem row : RowOK s.dual q := (valid_iff.mp h.src).1

theorem last_valid (hp : p.1+p.2 = xs.sum) (hr : RowOK s p) :
    Valid s.dual (finalSig s xs q).1 (finalSig s xs q).2 := by
  refine valid_iff.mpr ⟨finalSig_valid h.row hp hr,?_⟩
  have hn := (valid_iff.mp h.src).2
  simp only [finalSig,eqPair,Prod.fst_add,Prod.snd_add]
  omega

/-- The natural-number κ and the two final coordinates match (7.20).
This statement includes the parity check for actual B and D groups. -/
theorem split (hp : p.1+p.2 = xs.sum) (hr : RowOK s p) :
    let a : Signature := ⟨s.dual,q.1,q.2,h.src⟩
    let t : Signature := ⟨s,p.1,p.2,valid_iff.mpr ⟨hr,hp ▸ h.parity⟩⟩
    let b : Signature :=
      ⟨s.dual,(finalSig s xs q).1,(finalSig s xs q).2,h.last_valid hp hr⟩
    Split t a b (kappa s xs.sum (q.1+q.2)) := by
  intro a t b
  refine ⟨by rw [show t.dim = xs.sum from hp]; exact h.size,rfl,rfl,rfl,rfl,?_⟩
  have hk := h.good.kappa_pos h.part.sorted h.size
  change q.1 + q.2 + _ = _
  simp only [half,t,Signature.dim,hp]
  cases s <;> simp only [kappa,orthogonal,quaternionic,ite_true,ite_false,
    Bool.false_eq_true] at hk ⊢ <;> omega

/-- The precise exponents used for the first and second quotient. -/
theorem convergence {μ : ℝ} (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (hp : p.1+p.2 = xs.sum) (hr : RowOK s p) :
    let N : ℝ := xs.sum
    let N' : ℝ := (q.1+q.2 : ℕ)
    let N'' : ℝ := ((finalSig s xs q).1+(finalSig s xs q).2 : ℕ)
    let D := μ + N - s.dual.nu N'
    let E := N' + N'' - 2*s.nu N
    0 < D ∧ 0 < E ∧ s.delta < D + E ∧
    s.nu N - N'' < N' - s.nu N - loss s.delta D := by
  have ht := (h.split hp hr).theorem_7_12 hμ
  simp only [ActualMargins.first,ActualMargins.second,exponent,Signature.dim,hp] at ht
  exact ht

end Setup
end BMSZ.Analysis.SectionTen
