import CombUnipotent.CountingProof.UnitaryCoordinates
import CombUnipotent.CountingProof.StandardProduct

/-! # The signature model and the original Hermitian space

Identify the form used for the determinant cover with the Hermitian
model in the split criterion. Its inertia is computed on the two coordinate
subspaces. Transport to any space of that signature now uses classification.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix

variable {b g : GroupLabel}
open BMSZ.TypeA.Induction Module
open scoped ComplexConjugate

def signatureSpace (g : GroupLabel) : UnitaryData (V g) where
  form := {
    B := Q g
    add x y z := by simp [Q, mul_add, add_mul, Finset.sum_add_distrib]
    smul a x y := by
      simp only [Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    herm x y := by
      simp only [Q, map_sum, map_mul, sign_real, starRingEnd_self_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  }
  regular x h := by
    funext i
    have he : Q g x (Pi.single i 1) = 0 := h _
    rcases i with i | i <;>
      simpa [Q, Pi.single_apply, Covariant.sign] using he

def plusAxes (g : GroupLabel) : (Fin g.2.1 → ℂ) →ₗ[ℂ] V g where
  toFun x := Sum.elim x 0
  map_add' x y := by funext i; cases i <;> simp
  map_smul' c x := by funext i; cases i <;> simp

def minusAxes (g : GroupLabel) : (Fin g.2.2 → ℂ) →ₗ[ℂ] V g where
  toFun x := Sum.elim 0 x
  map_add' x y := by funext i; cases i <;> simp
  map_smul' c x := by funext i; cases i <;> simp

theorem coordinate_pos {m : ℕ} (x : Fin m → ℂ) (hx : x ≠ 0) :
    0 < ∑ i, Complex.normSq (x i) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩

theorem signature_indices (g : GroupLabel) : (signatureSpace g).form.indices ⊤ = g.2 := by
  have hp : g.2.1 ≤ ((signatureSpace g).form.indices ⊤).1 := by
    refine ((signatureSpace g).form.frame_spec 1 ⊤).2 ⟨plusAxes g, fun _ ↦ trivial, ?_⟩
    intro x hx
    change 0 < (1 : ℝ) * (Q g (plusAxes g x) (plusAxes g x)).re
    simpa [Q, Fintype.sum_sum_type, plusAxes, Covariant.sign, Complex.mul_conj,
      Complex.re_sum] using coordinate_pos x hx
  have hn : g.2.2 ≤ ((signatureSpace g).form.indices ⊤).2 := by
    refine ((signatureSpace g).form.frame_spec (-1) ⊤).2 ⟨minusAxes g, fun _ ↦ trivial, ?_⟩
    intro x hx
    change 0 < (-1 : ℝ) * (Q g (minusAxes g x) (minusAxes g x)).re
    simpa [Q, Fintype.sum_sum_type, minusAxes, Covariant.sign, Complex.mul_conj,
      Complex.re_sum, Finset.sum_neg_distrib] using coordinate_pos x hx
  have hd := (signatureSpace g).dimension
  rw [show finrank ℂ (V g) = g.2.1 + g.2.2 by simp [V, Axis]] at hd
  exact Prod.ext (by omega) (by omega)

theorem coordinates {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (Y : UnitaryData W) :
    (∃ e : V g ≃ₗ[ℂ] W, Isometry.Preserves (signatureSpace g).form Y.form e) ↔
      g.2 = Y.form.indices ⊤ := by
  rw [Isometry.classify (signatureSpace g).regular Y.regular, signature_indices]

theorem split_preserves (cv : Bool) (b g : GroupLabel) :
    Isometry.Preserves (signatureSpace (ambient cv b g)).form
      ((signatureSpace b).product (signatureSpace g)).form (split cv b g) :=
  fun v w ↦ (split_form v w).symm

end BMSZ.Counting.Standard.UnitaryBlocks
