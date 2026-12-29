import CombUnipotent.Theory.JAMSEntryWeight

/-! # The Hermitian bracket, its trace pairing and normalization -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped ComplexOrder
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open Module

theorem trace_root_bracket {f : Family} {n : ℕ} (h x : f.Lie n) :
    (h.val * (⁅x,dagger x⁆ : f.Lie n).val).trace = ((⁅h,x⁆ : f.Lie n).val * x.valᴴ).trace := by
  change (h.val * (x.val * x.valᴴ - x.valᴴ * x.val)).trace =
    ((h.val * x.val - x.val * h.val) * x.valᴴ).trace
  rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub]
  rw [← mul_assoc h.val x.val x.valᴴ, ← mul_assoc h.val x.valᴴ x.val]
  rw [Matrix.trace_mul_cycle h.val x.valᴴ x.val]

theorem root_bracket_hermitian {f : Family} {n : ℕ} (x : f.Lie n) :
    (⁅x,dagger x⁆ : f.Lie n).valᴴ = (⁅x,dagger x⁆ : f.Lie n).val := by
  change (x.val * x.valᴴ - x.valᴴ * x.val)ᴴ =
    x.val * x.valᴴ - x.valᴴ * x.val
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem root_square_nonzero {f : Family} {n : ℕ} {x : f.Lie n} (hx : x ≠ 0) :
    (x.val * x.valᴴ).trace ≠ 0 := by
  intro h
  rw [Matrix.trace_mul_comm] at h
  have hA : x.val = 0 := trace_pair_detects_zero h
  exact hx (Subtype.ext hA)

theorem normalize_opposite {f : Family} {n : ℕ} {α : Module.Dual ℂ (matrixDiagonal f n)} {x : f.Lie
    n} {y : f.Lie n} (hy : y ≠ 0) (he : ∀ H : matrixDiagonal f n, ⁅H.val,y⁆ = (-α) H • y) (H :
    matrixDiagonal f n) (hH : ⁅x,y⁆ = H.val) (ha : α H ≠ 0) :
    ∃ (h : matrixDiagonal f n) (z : f.Lie n), α h = 2 ∧ z ≠ 0 ∧ (∀ d : matrixDiagonal f n,
      ⁅d.val,z⁆ = (-α) d • z) ∧ ⁅x,z⁆ = h.val := by
  let c : ℂ := 2 / α H
  have hc : c ≠ 0 := by
    dsimp [c]
    exact div_ne_zero two_ne_zero ha
  refine ⟨c • H, c • y, ?_, smul_ne_zero hc hy, ?_, ?_⟩
  · rw [map_smul]
    change c * α H = 2
    dsimp [c]
    exact div_mul_cancel₀ _ ha
  · intro d
    rw [lie_smul, he d]
    exact smul_comm c ((-α) d) y
  · rw [lie_smul, hH]
    rfl

end BMSZ.Theory.Paper.JAMS.Family
