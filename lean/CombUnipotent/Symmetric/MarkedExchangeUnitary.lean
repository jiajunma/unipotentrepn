import CombUnipotent.Symmetric.MarkedExchangeForm

/-! # Opposite single signs on the underlying unitary group and both sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] {x : Marked n}
  {B : Basis (Fin n) ℂ W} {i j : Fin n}
  {X : UnitaryData W}

theorem unitary_noncompact [FiniteDimensional ℂ W] (h : x.UnitaryFrame X B)
    (hij : i ≠ j) (hi : x.partner i = i) (hj : x.partner j = j)
    (hs : ¬ (0 < X.form.val (B i) ↔ 0 < X.form.val (B j))) :
    letI := Frame.matrixTopology B
    ¬ commonCompact X.group.subtype 1 B (root B i j) := by
  let := Frame.matrixTopology B
  intro hc
  obtain ⟨t, he⟩ := opposite_squares h hi hj hs
  obtain ⟨K, hk, ht⟩ := exchange_mem (B.unitsSMul t) hij X.group.subtype 1
    (commonCompact_scaled hij t hc)
  have hx := exchange_unitary (unitary_frame_scale h t) hij hi hj he
  obtain ⟨v, hv, hv'⟩ := exchange_expands (B.unitsSMul t) hij
  exact hv (unitary_no_expansion B X K hk hx ht one_ne_zero hv')

open Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature

theorem sheet_noncompact {g : GroupLabel} {C : Basis (Fin n) ℂ (V g)}
    (h : x.UnitaryFrame (signatureSpace g) C) (hij : i ≠ j)
    (hi : x.partner i = i) (hj : x.partner j = j)
    (hs : ¬ (0 < (signatureSpace g).form.val (C i) ↔ 0 < (signatureSpace g).form.val (C j))) :
    ¬ commonCompact (Sheet.linear g) (scalar g) C (root C i j) := by
  intro hc
  obtain ⟨t, he⟩ := opposite_squares h hi hj hs
  obtain ⟨K, hk, ht⟩ := exchange_mem (C.unitsSMul t) hij (Sheet.linear g) (scalar g)
    (commonCompact_scaled hij t hc)
  have hx := exchange_unitary (unitary_frame_scale h t) hij hi hj he
  obtain ⟨v, hv, hv'⟩ := exchange_expands (C.unitsSMul t) hij
  exact hv (sheet_no_expansion hk hx ht one_ne_zero hv')

end BMSZ.Counting.Symmetric.Marked.Cartan
