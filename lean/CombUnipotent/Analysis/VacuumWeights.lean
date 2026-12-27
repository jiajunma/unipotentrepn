import CombUnipotent.Analysis.VacuumIntegral
import CombUnipotent.Analysis.OscillatorWeightsTensor

/-!
# Gaussian overlaps from the defining spectra

The symmetric list of weights determines the product for any ordering of
the positive symplectic parameters. Zero weights count with multiplicity.
-/

noncomputable section
namespace BMSZ.Analysis.Vacuum
open Real Finset RankOne Weights

variable {n m l c z z' : ℕ} {I J : Type*} {a : I → ℝ} {b : J → ℝ}
  {t : Coord n} {r : Coord m} {w : Coord l}

@[simp] theorem overlap_neg (x : ℝ) : overlap (-x) = overlap x := by
  rw [overlap_eq, cosh_neg, ← overlap_eq]

def row (c z : ℕ) (x : ℝ) (r : Coord m) : ℝ :=
  (∏ j, kernel x (r j) ^ c) * overlap x ^ z

theorem row_eq (x : ℝ) (r : Coord m) (c z : ℕ) :
    ∏ j : Axes m c z, overlap (x + axis r j) = row c z x r := by
  rw [prod_axes c z r (fun y ↦ overlap (x + y))]
  simp only [row, kernel, sub_eq_add_neg, add_zero]

theorem row_neg (x : ℝ) (r : Coord m) (c z : ℕ) : row c z (-x) r = row c z x r := by
  rw [← row_eq, ← row_eq, ← Equiv.prod_comp (reverseAxes m c z)
    (fun j ↦ overlap (-x + axis r j))]
  simp only [axis_reverse, ← neg_add, overlap_neg]

def coefficient (c z z' : ℕ) (t : Coord n) (r : Coord m) : ℝ :=
  (∏ i, row c z' (t i) r ^ c) * (∏ j, overlap (r j) ^ c) ^ z

theorem coefficient_pos (c z z' : ℕ) (t : Coord n) (r : Coord m) :
    0 < coefficient c z z' t r := by
  have h (x : ℝ) : 0 < row c z' x r := by
    rw [← row_eq]
    exact prod_pos fun _ _ ↦ overlap_pos _
  exact mul_pos (prod_pos fun _ _ ↦ pow_pos (h _) _)
    (pow_pos (prod_pos fun _ _ ↦ pow_pos (overlap_pos _) _) _)

private theorem full_product (c z z' : ℕ) (t : Coord n) (r : Coord m) :
    ∏ p : Axes n c z × Axes m c z', overlap (axis t p.1 + axis r p.2) =
      coefficient c z z' t r ^ 2 := by
  have hz : row c z' 0 r = (∏ j, overlap (r j) ^ c) ^ 2 := by
    simp only [row, kernel, zero_add, zero_sub, overlap_neg, overlap_zero, one_pow,
      mul_one, mul_pow, prod_mul_distrib, sq]
  rw [Fintype.prod_prod_type]
  simp_rw [row_eq]
  rw [prod_axes c z t (fun x ↦ row c z' x r)]
  simp only [row_neg, hz, coefficient, sq, mul_pow, prod_mul_distrib]
  ring

theorem spectral_product (h : Symplectic a b w) (s : Spectrum c z t a)
    (s' : Spectrum c z' r b) : (∏ i, overlap (w i)) = coefficient c z z' t r := by
  let := Fintype.ofEquiv _ s.enum.symm
  let := Fintype.ofEquiv _ s'.enum.symm
  have hs : (∏ p : Fin l × Bool, overlap (pm (w p.1) p.2)) =
      (∏ i, overlap (w i)) ^ 2 := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, pm, ite_true, Bool.false_eq_true, ite_false, overlap_neg,
      prod_mul_distrib, sq]
  apply (sq_eq_sq₀ (prod_nonneg fun _ _ ↦ (overlap_pos _).le) (coefficient_pos ..).le).mp
  rw [← hs, ← full_product, ← Equiv.prod_comp h.enum (fun p ↦ overlap (pm (w p.1) p.2)),
    ← Equiv.prod_comp (Equiv.prodCongr s.enum s'.enum)
      (fun p ↦ overlap (axis t p.1 + axis r p.2))]
  exact prod_congr rfl fun p _ ↦ congrArg overlap (h.log_weight s s' p).symm

theorem gaussian_spectrum (h : Symplectic a b w) (s : Spectrum c z t a)
    (s' : Spectrum c z' r b) (ζ : ℂ) :
    (∫ x, schrodinger w ζ (vector l) (vector l) x) =
      ζ * (coefficient c z z' t r : ℂ) := by
  rw [gaussian_integral, spectral_product h s s']

theorem rank_one (t r : Coord 1) (c : ℕ) :
    coefficient c 0 0 t r = kernel (t 0) (r 0) ^ (c * c) := by
  simp [coefficient, row, pow_mul]

end BMSZ.Analysis.Vacuum
