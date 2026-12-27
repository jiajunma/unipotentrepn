import CombUnipotent.Analysis.OscillatorWeights

/-!
# All tensor weights and the symplectic parameters

The input is a matching of full eigenvalue lists, with multiplicity.
In particular neither the dimension of the Schrödinger model nor the
sum of its nonnegative logarithms is postulated.
-/

noncomputable section
namespace BMSZ.Analysis.Weights
open Finset Real

variable {n m l c z z' : ℕ} {I J : Type*}

private theorem add_axis_sum (c z : ℕ) (r : Coord m) (x : ℝ) :
    ∑ j : Axes m c z, |x + axis r j| =
      c * (∑ j, (|x + r j| + |x - r j|)) + z * |x| := by
  simpa only [sub_eq_add_neg,add_zero] using sum_axes c z r (fun y ↦ |x + y|)

private theorem neg_axis_sum (c z : ℕ) (r : Coord m) (x : ℝ) :
    ∑ j : Axes m c z, |-x + axis r j| =
      ∑ j : Axes m c z, |x + axis r j| := by
  rw [← Equiv.sum_comp (reverseAxes m c z) (fun j ↦ |-x + axis r j|)]
  simp only [axis_reverse,← neg_add,abs_neg]

private theorem axis_mass (c z : ℕ) (r : Coord m) :
    ∑ j : Axes m c z, |axis r j| = 2 * c * mass r := by
  rw [sum_axes c z r (fun y ↦ |y|)]
  simp only [abs_zero,abs_neg,sum_add_distrib,mass]
  ring

/-- Absolute mass of the tensor log weights, including the two zero blocks. -/
theorem tensor_mass (c z z' : ℕ) (t : Coord n) (r : Coord m) :
    ∑ p : Axes n c z × Axes m c z', |axis t p.1 + axis r p.2| =
      2 * weightSum c (2*c*n + z : ℝ) (2*c*m + z' : ℝ) t r := by
  rw [Fintype.sum_prod_type,sum_axes c z t (fun x ↦ ∑ j : Axes m c z', |x + axis r j|)]
  simp only [neg_axis_sum,zero_add,axis_mass,add_axis_sum,weightSum,mass,sum_add_distrib,
    ← mul_sum]
  ring

variable {a : I → ℝ} {b : J → ℝ} {t : Coord n} {r : Coord m} {w : Coord l}

/-- Every tensor line is matched to one of the two opposite symplectic
weights, including both lines of a zero parameter. -/
structure Symplectic (a : I → ℝ) (b : J → ℝ) (w : Coord l) where
  nonneg : ∀ i, 0 ≤ w i
  enum : I × J ≃ Fin l × Bool
  value : ∀ p, a p.1 * b p.2 = exp (pm (w (enum p).1) (enum p).2)

theorem Symplectic.dim [Fintype I] [Fintype J] (h : Symplectic a b w) :
    2 * l = Fintype.card I * Fintype.card J := by
  simpa only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm] using
    (Fintype.card_congr h.enum).symm

theorem Symplectic.dim_explicit (h : Symplectic a b w) (s : Spectrum c z t a)
    (s' : Spectrum c z' r b) : 2 * l = (2*c*n + z) * (2*c*m + z') := by
  let := Fintype.ofEquiv _ s.enum.symm
  let := Fintype.ofEquiv _ s'.enum.symm
  rw [h.dim,s.dim,s'.dim]

theorem Symplectic.log_weight (h : Symplectic a b w) (s : Spectrum c z t a)
    (s' : Spectrum c z' r b) (p : I × J) :
    axis t (s.enum p.1) + axis r (s'.enum p.2) = pm (w (h.enum p).1) (h.enum p).2 := by
  apply exp_injective
  rw [exp_add,← s.value,← s'.value,h.value]

theorem Symplectic.full_mass (h : Symplectic a b w) :
    ∑ p : Fin l × Bool, |pm (w p.1) p.2| = 2 * ∑ i, w i := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,pm,ite_true,Bool.false_eq_true,ite_false,abs_neg,
    abs_of_nonneg (h.nonneg _),sum_add_distrib,two_mul]

/-- The numerical hypothesis of the Schrödinger estimate follows from matching
the defining spectra and the opposite symplectic eigenlines. -/
theorem Symplectic.weightSum_eq (h : Symplectic a b w) (s : Spectrum c z t a)
    (s' : Spectrum c z' r b) :
    ∑ i, w i = weightSum c (2*c*n + z : ℝ) (2*c*m + z' : ℝ) t r := by
  let := Fintype.ofEquiv _ s.enum.symm
  let := Fintype.ofEquiv _ s'.enum.symm
  apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
  rw [← h.full_mass,← tensor_mass,← Equiv.sum_comp h.enum (fun p ↦ |pm (w p.1) p.2|),
    ← Equiv.sum_comp (Equiv.prodCongr s.enum s'.enum)
      (fun p ↦ |axis t p.1 + axis r p.2|)]
  exact sum_congr rfl fun p _ ↦ congrArg abs (h.log_weight s s' p).symm

theorem Symplectic.weightSum_dim [Fintype I] [Fintype J] (h : Symplectic a b w)
    (s : Spectrum c z t a) (s' : Spectrum c z' r b) :
    ∑ i, w i = weightSum c (Fintype.card I) (Fintype.card J) t r := by
  rw [s.dim,s'.dim]
  push_cast
  exact h.weightSum_eq s s'

end BMSZ.Analysis.Weights
