import CombUnipotent.Symmetric.MarkedUnitaryFrame

/-! # Changing the scale on Hermitian singles and hyperbolic pairs -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Orbit
open scoped ComplexConjugate

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem ratio_pos (H : Hermitian V) {v w : V} (hv : H.B v v ≠ 0) (hw : H.B w w ≠ 0)
    (hp : 0 < H.val v ↔ 0 < H.val w) : 0 < (H.B v v / H.B w w).re := by
  have he (z : V) : (H.val z : ℂ) = H.B z z := Complex.conj_eq_iff_re.mp (H.herm _ _)
  rw [← he, ← he w, ← Complex.ofReal_div, Complex.ofReal_re]
  by_cases hh : 0 < H.val v
  · exact div_pos hh (hp.mp hh)
  · have hl : H.val v ≠ 0 := fun hz ↦ hv (by rw [← he, hz, Complex.ofReal_zero])
    have hr : H.val w ≠ 0 := fun hz ↦ hw (by rw [← he, hz, Complex.ofReal_zero])
    exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp hh) hl)
      (lt_of_le_of_ne (not_lt.mp (mt hp.mpr hh)) hr)

theorem unitary_single (r : ℂ) (h : conj r = r) (hp : 0 < r.re) :
    ∃ t : ℂˣ, (t : ℂ) * conj (t : ℂ) = r := by
  have hn : (Real.sqrt r.re : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
  refine ⟨Units.mk0 _ hn, ?_⟩
  change (Real.sqrt r.re : ℂ) * conj (Real.sqrt r.re : ℂ) = r
  rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hp.le]
  exact Complex.conj_eq_iff_re.mp h

theorem unitary_scale (x : Marked n) (r : Fin n → ℂ) (hn : ∀ i, r i ≠ 0)
    (h : ∀ i, conj (r i) = r (x.partner i)) (hp : ∀ i, x.partner i = i → 0 < (r i).re) :
    ∃ t : Fin n → ℂˣ, ∀ i, (t i : ℂ) * conj (t (x.partner i) : ℂ) = r i := by
  have hs (i : Fin n) : ∃ z : ℂˣ, x.partner i = i → (z : ℂ) * conj (z : ℂ) = r i := by
    by_cases hi : x.partner i = i
    · obtain ⟨z, hz⟩ := unitary_single (r i) (by rw [h, hi]) (hp i hi)
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨1, fun hh ↦ (hi hh).elim⟩
  choose z hz using hs
  refine ⟨fun i ↦ if x.partner i = i then z i else
    if i < x.partner i then Units.mk0 (r i) (hn i) else 1, ?_⟩
  intro i
  rcases lt_trichotomy i (x.partner i) with hi | hi | hi
  · simp [x.twice i, hi, hi.ne, hi.ne', hi.not_gt]
  · simp only [hi.symm, ite_true]
    exact hz i hi.symm
  · simp [x.twice i, hi, hi.ne, hi.ne', hi.not_gt, h]

end BMSZ.Counting.Symmetric.Marked.Frame
