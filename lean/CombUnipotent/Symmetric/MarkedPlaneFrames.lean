import CombUnipotent.Symmetric.MarkedLinearFrame
import CombUnipotent.Symmetric.MarkedUnitaryTransport

/-! # Separate normalizations on exchanged lines and Hermitian singles -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Orbit
open scoped ComplexConjugate

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {B : Basis (Fin n) ℂ V} {x : Marked n} {q : Bool}

theorem scaled_basis (B : Basis (Fin n) ℂ V) (t : Fin n → ℂˣ) (k : Fin n) :
    B.unitsSMul t k = (t k : ℂ) • B k := by
  rw [Basis.unitsSMul_apply]
  rfl

theorem linear_frame_scale {X : LinearData q V} (h : x.LinearFrame X B) (t : Fin n → ℂˣ) :
    x.LinearFrame X (B.unitsSMul t) := by
  intro k
  obtain ⟨c, hc⟩ := h k
  refine ⟨star (t k) * c / t (x.partner k), ?_⟩
  rw [scaled_basis, scaled_basis, map_smulₛₗ, hc, smul_smul, smul_smul, Units.val_div_eq_div_val,
    Units.val_mul, div_mul_cancel₀ _ (t _).ne_zero]
  rfl

theorem normalize_exchanged {X : LinearData q V} (h : x.LinearFrame X B)
    {i j : Fin n} (hij : i ≠ j) (hp : x.partner i = j) :
    ∃ t : Fin n → ℂˣ, X.J (B.unitsSMul t i) = B.unitsSMul t j ∧
      X.J (B.unitsSMul t j) = jsign q • B.unitsSMul t i := by
  obtain ⟨c, hc⟩ := h i
  let t (k : Fin n) : ℂˣ := if k = j then c else 1
  have hi : X.J (B.unitsSMul t i) = B.unitsSMul t j := by
    simp only [scaled_basis, t, if_neg hij, if_true, Units.val_one, one_smul, hc, hp]
  exact ⟨t, hi, by rw [← hi, X.square]⟩

theorem unitary_frame_scale {X : UnitaryData V} (h : x.UnitaryFrame X B) (t : Fin n → ℂˣ) :
    x.UnitaryFrame X (B.unitsSMul t) := by
  intro i j
  rw [scaled_basis, scaled_basis, X.form.smul, X.form.smul_right, ← h i j]
  simp [mul_ne_zero_iff, (t i).ne_zero, (t j).ne_zero]

theorem normalize_square (Q : Hermitian V) (v : V) (h : Q.B v v ≠ 0) :
    ∃ c : ℂˣ, Q.B ((c : ℂ) • v) ((c : ℂ) • v) = if 0 < Q.val v then 1 else -1 := by
  let s : ℂ := if 0 < Q.val v then 1 else -1
  have hs : conj s = s := by unfold s; split <;> simp
  have he : (Q.val v : ℂ) = Q.B v v := Complex.conj_eq_iff_re.mp (Q.herm _ _)
  have hn : Q.val v ≠ 0 := fun hz ↦ h (by rw [← he, hz, Complex.ofReal_zero])
  have hp : 0 < (s / Q.B v v).re := by
    rw [← he]
    unfold s
    split
    · rename_i hpos
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_pos zero_lt_one hpos
    · rename_i hneg
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_pos_of_neg_of_neg neg_one_lt_zero (lt_of_le_of_ne (not_lt.mp hneg) hn)
  obtain ⟨c, hc⟩ := Frame.unitary_single _ (by rw [map_div₀, hs, Q.herm]) hp
  refine ⟨c, ?_⟩
  rw [Q.smul, Q.smul_right, ← mul_assoc, hc, div_mul_cancel₀ _ h]

theorem normalize_singles {X : UnitaryData V} (h : x.UnitaryFrame X B) :
    ∃ t : Fin n → ℂˣ, ∀ i, x.partner i = i →
      X.form.B (B.unitsSMul t i) (B.unitsSMul t i) = if 0 < X.form.val (B i) then 1 else -1 := by
  have hs (i : Fin n) : ∃ c : ℂˣ, x.partner i = i →
      X.form.B ((c : ℂ) • B i) ((c : ℂ) • B i) = if 0 < X.form.val (B i) then 1 else -1 := by
    by_cases hi : x.partner i = i
    · obtain ⟨c, hc⟩ := normalize_square X.form (B i) ((h i i).mpr hi.symm)
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨1, fun hh ↦ (hi hh).elim⟩
  choose t ht using hs
  exact ⟨t, fun i hi ↦ by rw [scaled_basis]; exact ht i hi⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
