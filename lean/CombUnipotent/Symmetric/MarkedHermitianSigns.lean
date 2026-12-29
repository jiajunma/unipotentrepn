import CombUnipotent.Symmetric.MarkedUnitaryFrame
import CombUnipotent.Symmetric.MarkedTransport

/-! # The signs on single lines are determined by the Hermitian form -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.UnitaryFrame
open Module Frame Standard Orbit
open scoped ComplexConjugate

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {X : UnitaryData V} {B C : Basis (Fin n) ℂ V} {x y : Marked n} {σ : S n}

def signed (h : x.UnitaryFrame X B) : Marked n where
  partner := x.partner
  twice := x.twice
  plus i := decide (0 < X.form.val (B i))
  single i hi := by
    have hp : 0 < X.form.val (B i) := of_decide_eq_true hi
    apply Eq.symm
    apply (h i i).mp
    intro hz
    simp [Hermitian.val, hz] at hp

theorem signed_partner (h : x.UnitaryFrame X B) : h.signed.partner = x.partner := rfl

theorem signed_plus (h : x.UnitaryFrame X B) (i : Fin n) :
    h.signed.plus i = true ↔ 0 < X.form.val (B i) :=
  decide_eq_true_iff

theorem signed_frame (h : x.UnitaryFrame X B) : h.signed.UnitaryFrame X B := h

theorem signed_iff (hb : x.UnitaryFrame X B) (hc : y.UnitaryFrame X C) (σ : S n) :
    σ • hb.signed = hc.signed ↔ (∀ i, y.partner (σ i) = σ (x.partner i)) ∧
      ∀ i, 0 < X.form.val (B i) ↔ 0 < X.form.val (C (σ i)) := by
  rw [move_iff, hb.signed_partner, hc.signed_partner]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [← hb.signed_plus i, ← hc.signed_plus (σ i)]
  cases hb.signed.plus i <;> cases hc.signed.plus (σ i) <;> decide

theorem signed_transport (hb : x.UnitaryFrame X B) (hc : y.UnitaryFrame X C)
    {g : X.group} (hg : Carries B C σ g.val) : σ • hb.signed = hc.signed := by
  rw [hb.signed_iff hc]
  constructor
  · intro i
    obtain ⟨a, ha⟩ := hg (x.partner i)
    obtain ⟨b, hk⟩ := hg i
    have hh := (hb (x.partner i) i).mpr rfl
    rw [← g.property, ha, hk, X.form.smul, X.form.smul_right] at hh
    apply Eq.symm
    apply (hc _ _).mp
    intro hz
    simp [hz] at hh
  · intro i
    obtain ⟨a, ha⟩ := hg i
    have hh : X.form.val (g.val (B i)) = X.form.val (B i) := congrArg Complex.re (g.property _ _)
    rw [← hh, ha, X.form.val_smul, mul_pos_iff_of_pos_left (Complex.normSq_pos.mpr a.ne_zero)]

end BMSZ.Counting.Symmetric.Marked.UnitaryFrame
