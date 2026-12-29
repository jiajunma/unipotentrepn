import CombUnipotent.Symmetric.MarkedPlaneQuaternionic
import CombUnipotent.Symmetric.MarkedPhaseOne

/-! # Compact subgroups on positive or negative definite pairs of lines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature
open scoped ComplexConjugate

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] {x : Marked n}
  {B : Basis (Fin n) ℂ W} {i j : Fin n} {X : UnitaryData W}

theorem definite_plane (h : x.UnitaryFrame X B) (hij : i ≠ j)
    (hi : x.partner i = i) (hj : x.partner j = j)
    (he : X.form.B (B j) (B j) = X.form.B (B i) (B i)) (p : UnitBlock) :
    planeAction B hij p ∈ X.group := by
  let f := planeAction B hij p
  have fi : f (B i) = p.val.1 • B i - conj p.val.2 • B j := plane_first B hij _ _
  have fj : f (B j) = p.val.2 • B i + conj p.val.1 • B j := plane_second B hij _ _
  have fo (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : f (B k) = B k :=
    plane_outside B hki hkj _ _
  have ho := h.pair_zero (i := i) (j := j) (by rw [hi]; exact hij.symm)
  obtain ⟨hii, hib, hjj⟩ := plane_isometry X.form (B i) (B j) ho he p.property
  have first (k : Fin n) : X.form.B (f (B i)) (f (B k)) = X.form.B (B i) (B k) := by
    by_cases hki : k = i
    · subst k
      rw [fi, hii]
    by_cases hkj : k = j
    · subst k
      rw [fi, fj, hib, ho]
    have hix := h.pair_zero (i := i) (j := k) (by rw [hi]; exact hki)
    have hjx := h.pair_zero (i := j) (j := k) (by rw [hj]; exact hkj)
    rw [fo k hki hkj, fi, hix]
    exact (plane_orthogonal X.form _ _ _ hix hjx _ _).1
  have second (k : Fin n) : X.form.B (f (B j)) (f (B k)) = X.form.B (B j) (B k) := by
    by_cases hki : k = i
    · subst k
      rw [← X.form.herm, first, X.form.herm]
    by_cases hkj : k = j
    · subst k
      rw [fj, hjj, he]
    have hix := h.pair_zero (i := i) (j := k) (by rw [hi]; exact hki)
    have hjx := h.pair_zero (i := j) (j := k) (by rw [hj]; exact hkj)
    rw [fo k hki hkj, fj, hjx]
    exact (plane_orthogonal X.form _ _ _ hix hjx _ _).2
  apply (unitary_basis_iff X B f).mpr
  intro k l
  by_cases hki : k = i
  · subst k
    exact first _
  by_cases hkj : k = j
  · subst k
    exact second _
  by_cases hli : l = i
  · subst l
    rw [← X.form.herm, first, X.form.herm]
  by_cases hlj : l = j
  · subst l
    rw [← X.form.herm, second, X.form.herm]
  rw [fo k hki hkj, fo l hli hlj]

theorem equal_squares (h : x.UnitaryFrame X B) {i j : Fin n}
    (hi : x.partner i = i) (hj : x.partner j = j)
    (hs : 0 < X.form.val (B i) ↔ 0 < X.form.val (B j)) :
    ∃ t : Fin n → ℂˣ, X.form.B (B.unitsSMul t j) (B.unitsSMul t j) =
      X.form.B (B.unitsSMul t i) (B.unitsSMul t i) := by
  obtain ⟨t, ht⟩ := normalize_singles h
  exact ⟨t, by simp only [ht i hi, ht j hj, hs]⟩

theorem unitary_compact (h : x.UnitaryFrame X B) (hij : i ≠ j)
    (hi : x.partner i = i) (hj : x.partner j = j)
    (hs : 0 < X.form.val (B i) ↔ 0 < X.form.val (B j)) :
    letI := Frame.matrixTopology B
    commonCompact X.group.subtype 1 B (root B i j) := by
  let := Frame.matrixTopology B
  obtain ⟨t, he⟩ := equal_squares h hi hj hs
  have hC := commonCompact_of_subgroup (B.unitsSMul t) hij X.group
    (definite_plane (unitary_frame_scale h t) hij hi hj he)
  rw [Frame.matrixTopology_eq (B.unitsSMul t) B] at hC
  exact commonCompact_of_scale B hij _ t (scaled_basis B t) hC

theorem sheet_compact {g : GroupLabel} {C : Basis (Fin n) ℂ (V g)}
    (h : x.UnitaryFrame (signatureSpace g) C) (hij : i ≠ j)
    (hi : x.partner i = i) (hj : x.partner j = j)
    (hs : 0 < (signatureSpace g).form.val (C i) ↔ 0 < (signatureSpace g).form.val (C j)) :
    commonCompact (Sheet.linear g) (scalar g) C (root C i j) := by
  obtain ⟨t, he⟩ := equal_squares h hi hj hs
  let B := C.unitsSMul t
  have hu := definite_plane (unitary_frame_scale h t) hij hi hj he
  have hd := plane_action_det B hij
  let f := planeAction B hij
  apply commonCompact_of_scale C hij B t (scaled_basis C t)
  exact commonCompact_of_plane B hij (phaseOne f hu hd)
    (phaseOne_continuous f hu hd B (plane_action_continuous B hij))
    (phaseOne_linear f hu hd) (phaseOne_scalar f hu hd)

end BMSZ.Counting.Symmetric.Marked.Cartan
