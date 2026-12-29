import CombUnipotent.Symmetric.MarkedExchangeBasis
import CombUnipotent.Symmetric.MarkedExchangeEquations
import CombUnipotent.Symmetric.MarkedExchangeReal

/-! # The infinitesimal isometry of a plane of signature (1,1) -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] {x : Marked n}
  {B : Basis (Fin n) ℂ W} {i j : Fin n}
  {X : UnitaryData W}

theorem opposite_squares (h : x.UnitaryFrame X B)
    (hi : x.partner i = i) (hj : x.partner j = j)
    (hs : ¬ (0 < X.form.val (B i) ↔ 0 < X.form.val (B j))) :
    ∃ t : Fin n → ℂˣ, X.form.B (B.unitsSMul t j) (B.unitsSMul t j) =
      -X.form.B (B.unitsSMul t i) (B.unitsSMul t i) := by
  obtain ⟨t, ht⟩ := normalize_singles h
  refine ⟨t, ?_⟩
  rw [ht i hi, ht j hj]
  exact opposite_square _ _ hs

theorem exchange_first_skew (h : x.UnitaryFrame X B) (hij : i ≠ j)
    (hi : x.partner i = i) (hj : x.partner j = j)
    (he : X.form.B (B j) (B j) = -X.form.B (B i) (B i)) (k : Fin n) :
    X.form.B (exchange B i j (B i)) (B k) + X.form.B (B i) (exchange B i j (B k)) = 0 := by
  have fi : exchange B i j (B i) = B j := exchange_first B hij
  rw [fi]
  by_cases hki : k = i
  · subst k
    have ha := h.pair_zero (i := i) (j := j) (by rw [hi]; exact hij.symm)
    have hb := h.pair_zero (i := j) (j := i) (by rw [hj]; exact hij)
    rw [fi, ha, hb, add_zero]
  by_cases hkj : k = j
  · subst k
    rw [exchange_second B hij, he, neg_add_cancel]
  have ho : exchange B i j (B k) = 0 := exchange_outside B hki hkj
  have hb := h.pair_zero (i := j) (j := k) (by rw [hj]; exact hkj)
  rw [ho, hb, X.form.zero_right, add_zero]

theorem exchange_unitary [FiniteDimensional ℂ W] (h : x.UnitaryFrame X B) (hij : i ≠ j)
    (hi : x.partner i = i) (hj : x.partner j = j)
    (he : X.form.B (B j) (B j) = -X.form.B (B i) (B i)) :
    exchange B i j ∈ unitaryLie X := by
  apply (mem_unitaryLie X _).mpr
  apply skew_of_basis B
  have first := exchange_first_skew h hij hi hj he
  have second := exchange_first_skew h hij.symm hj hi (by rw [he, neg_neg])
  rw [exchange_flip B j i] at second
  intro k l
  by_cases hki : k = i
  · subst k
    exact first l
  by_cases hkj : k = j
  · subst k
    exact second l
  by_cases hli : l = i
  · subst l
    exact skew_swap (n := n) X.form _ _ _ (first k)
  by_cases hlj : l = j
  · subst l
    exact skew_swap (n := n) X.form _ _ _ (second k)
  have ho (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) : exchange B i j (B k) = 0 :=
    exchange_outside B hi hj
  rw [ho k hki hkj, ho l hli hlj]
  simp

end BMSZ.Counting.Symmetric.Marked.Cartan
