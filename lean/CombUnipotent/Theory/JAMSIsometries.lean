import CombUnipotent.Theory.JAMSCharacter

/-! # Full matrix isometries and their conjugation on the Lie generators -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem isometry_mul {f : Family} {n : ℕ} (g : (Mat n)ˣ) (hg : g.valᵀ * f.gram n * g.val = f.gram
    n) (h : (Mat n)ˣ) (hh : h.valᵀ * f.gram n * h.val = f.gram n) :
    (g * h).valᵀ * f.gram n * (g * h).val = f.gram n := by
  change (g.val * h.val)ᵀ * f.gram n * (g.val * h.val) = f.gram n
  rw [Matrix.transpose_mul]
  calc
    h.valᵀ * g.valᵀ * f.gram n * (g.val * h.val) =
        h.valᵀ * (g.valᵀ * f.gram n * g.val) * h.val := by
      simp only [mul_assoc]
    _ = h.valᵀ * f.gram n * h.val := by rw [hg]
    _ = f.gram n := hh

theorem skew_intertwiner_unique {f : Family} {n : ℕ} (g : (Mat n)ˣ) {x y : f.Lie n} (h : y.val *
    g.val = g.val * x.val) :
    y.val = g.val * x.val * g.inv := by
  rw [← h, mul_assoc, g.val_inv, mul_one]

theorem skew_conjugate_lie {f : Family} {n : ℕ} (g : (Mat n)ˣ) (x y : f.Lie n) :
    g.val * (⁅x, y⁆ : f.Lie n).val * g.inv = (g.val * x.val * g.inv) * (g.val * y.val * g.inv) -
      (g.val * y.val * g.inv) * (g.val * x.val * g.inv) := by
  have hmul (A B : Mat n) :
      (g.val * A * g.inv) * (g.val * B * g.inv) =
        g.val * (A * B) * g.inv := by
    calc
      (g.val * A * g.inv) * (g.val * B * g.inv) =
          g.val * A * (g.inv * g.val) * B * g.inv := by noncomm_ring
      _ = g.val * A * B * g.inv := by rw [g.inv_val, mul_one]
      _ = g.val * (A * B) * g.inv := by noncomm_ring
  change g.val * (x.val * y.val - y.val * x.val) * g.inv =
    (g.val * x.val * g.inv) * (g.val * y.val * g.inv) -
      (g.val * y.val * g.inv) * (g.val * x.val * g.inv)
  rw [mul_sub, sub_mul, hmul x.val y.val, hmul y.val x.val]

theorem enveloping_ext {f : Family} {n : ℕ} {a b : f.U n →ₐ[ℂ] f.U n} (h : ∀ x : f.Lie n, a (ι ℂ x)
    = b (ι ℂ x)) :
    a = b := by
  apply UniversalEnvelopingAlgebra.hom_ext
  exact LieHom.ext fun x ↦ h x

theorem isometry_scalar {f : Family} {n : ℕ} (c : ℂˣ) (hc : (c : ℂ) ^ 2 = 1) :
    ((c : ℂ) • (1 : Mat n))ᵀ * f.gram n * ((c : ℂ) • (1 : Mat n)) = f.gram n := by
  rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, smul_smul, ← pow_two, hc, one_smul]

theorem isometry_inv {f : Family} {n : ℕ} (g : (Mat n)ˣ) (hg : g.valᵀ * f.gram n * g.val = f.gram
    n) :
    (g⁻¹).valᵀ * f.gram n * (g⁻¹).val = f.gram n := by
  change g.invᵀ * f.gram n * g.inv = f.gram n
  calc
    g.invᵀ * f.gram n * g.inv =
        g.invᵀ * (g.valᵀ * f.gram n * g.val) * g.inv :=
      congrArg (fun M : Mat n => g.invᵀ * M * g.inv) hg.symm
    _ = f.gram n := by
      rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul,
        g.val_inv, Matrix.transpose_one, one_mul, mul_assoc,
        g.val_inv, mul_one]

theorem skew_conjugate {f : Family} {n : ℕ} (g : (Mat n)ˣ) (hg : g.valᵀ * f.gram n * g.val = f.gram
    n) (x : f.Lie n) :
    g.val * x.val * g.inv ∈ skewAdjointMatricesLieSubalgebra (f.gram n) := by
  have hx := x.property
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hx
  change x.valᵀ * f.gram n = f.gram n * (-x.val) at hx
  have h₁ : g.valᵀ * f.gram n = f.gram n * g.inv := by
    have h := congrArg (fun a : Mat n => a * g.inv) hg
    simpa only [mul_assoc, g.val_inv, mul_one] using h
  have h₂ : g.invᵀ * f.gram n = f.gram n * g.val := by
    have h := congrArg (fun a : Mat n => g.invᵀ * a) hg
    change g.invᵀ * (g.valᵀ * f.gram n * g.val) = g.invᵀ * f.gram n at h
    rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, g.val_inv,
      Matrix.transpose_one, one_mul] at h
    exact h.symm
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (g.val * x.val * g.inv)ᵀ * f.gram n =
    f.gram n * (-(g.val * x.val * g.inv))
  rw [Matrix.transpose_mul, Matrix.transpose_mul, mul_assoc, mul_assoc, h₁,
    ← mul_assoc x.valᵀ, hx, mul_assoc (f.gram n), ← mul_assoc g.invᵀ, h₂]
  simp only [mul_neg, neg_mul, mul_assoc]

end BMSZ.Theory.Paper.JAMS.Family
