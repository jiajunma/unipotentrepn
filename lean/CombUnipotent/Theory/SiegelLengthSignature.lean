import CombUnipotent.Theory.SiegelLengthAggregate
import CombUnipotent.Theory.SiegelPowersAll
import CombUnipotent.Theory.SiegelLengthParameter

/-! # The doubled group has the required split signature -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem)

theorem split_rank :
    P.R.sig.p = rank P.s P.xs.sum ∧ P.R.sig.q = rank P.s P.xs.sum := by
  let i := P.factors.k
  have h := P.family.split P.setup (Submodule.zero_mem _) i
  have he : ActualMargins.half (P.family.S i).sig = rank P.s P.xs.sum := by
    rw [ActualMargins.half,P.family.kind,SiegelVacuum.size P.setup i P.family]
    cases P.s <;> rfl
  rw [(P.family.d i).signature.left,(P.family.d i).signature.right,h.left,h.right,
    ← add_assoc,← add_assoc,add_comm P.A.sig.q]
  exact ⟨h.ambient.trans he,h.ambient.trans he⟩

theorem target_kind : P.R.sig.kind = target P.s := by
  let i := P.factors.k
  have ha : P.A.sig.kind = P.s.dual := by rw [(P.family.d i).src,P.family.kind]
  have hp : P.R.sig.kind ≠ .B := by
    intro h
    have he := P.R.sig.valid
    rw [h] at he
    have hd := (split_rank P).1.trans (split_rank P).2.symm
    simp [RootDensity.Valid,hd] at he
    omega
  have hk : P.R.sig.kind = P.s.dual ∨
      (P.R.sig.kind = .D ∧ (P.s.dual = .B ∨ P.s.dual = .D)) := by
    rcases (P.family.d i).signature.kinds with h|h
    · have ht := h.2.1
      rw [ActualExtension.orth,ha] at ht
      exact .inr ⟨h.1.resolve_left hp,ht⟩
    exact .inl (h.1.trans ha)
  generalize P.s = s at hk ⊢
  cases s <;> simp [Kind.dual,target] at hk ⊢ <;> tauto

theorem admitted : Admitted P.R P.s P.xs.sum :=
  ⟨P.setup.size,P.setup.parity,target_kind P,split_rank P,(P.family.phase P.factors.k).large⟩

end BMSZ.Theory.SiegelLength
