import CombUnipotent.Analysis.Cartan

/-!
# The defining spectra in Construction §6.2

Each Cartan coordinate contributes c positive and c opposite log weights,
and the remaining z weights are zero. We retain an arbitrary indexing of
the actual eigenvalues via a weight-preserving equivalence. In particular,
coincident or zero Cartan coordinates do not identify their eigenlines.
-/

noncomputable section
namespace BMSZ.Analysis.Weights
open Finset Real

variable {n m l c z z' : ℕ} {I J : Type*}

/-- Index set with multiplicity, including the remaining zero log weights. -/
abbrev Axes (n c z : ℕ) := (Fin n × Fin c × Bool) ⊕ Fin z

def pm (x : ℝ) (b : Bool) := if b then x else -x

def axis (t : Coord n) : Axes n c z → ℝ
  | .inl (i,_,b) => pm (t i) b
  | .inr _ => 0

theorem axes_card (n c z : ℕ) : Fintype.card (Axes n c z) = 2 * c * n + z := by
  simp [Axes]
  ring

/-- An enumeration of actual diagonal eigenvalues with their multiplicities. -/
structure Spectrum (c z : ℕ) (t : Coord n) (a : I → ℝ) where
  enum : I ≃ Axes n c z
  value : ∀ i, a i = exp (axis t (enum i))

variable {t : Coord n} {r : Coord m} {a : I → ℝ} {b : J → ℝ}

theorem Spectrum.dim [Fintype I] (s : Spectrum c z t a) :
    Fintype.card I = 2 * c * n + z :=
  (Fintype.card_congr s.enum).trans (axes_card ..)

theorem Spectrum.positive (s : Spectrum c z t a) (i : I) : 0 < a i := by
  rw [s.value]
  exact exp_pos _

def reverseAxes (n c z : ℕ) : Equiv.Perm (Axes n c z) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.swap true false))) (Equiv.refl _)

theorem axis_reverse (i : Axes n c z) :
    axis t (reverseAxes n c z i) = -axis t i := by
  rcases i with ⟨i,j,_|_⟩|k <;> simp [axis,pm,reverseAxes]

/-- Taking the dual defining module preserves the list up to permutation. -/
def Spectrum.dual (s : Spectrum c z t a) : Spectrum c z t (fun i ↦ (a i)⁻¹) where
  enum := s.enum.trans (reverseAxes n c z)
  value i := by rw [Equiv.trans_apply,axis_reverse,exp_neg,s.value]

theorem sum_axes (c z : ℕ) (t : Coord n) (f : ℝ → ℝ) :
    ∑ i : Axes n c z, f (axis t i) =
      c * (∑ i, (f (t i) + f (-t i))) + z * f 0 := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,axis,pm,ite_true,Bool.false_eq_true,
    ite_false,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]

theorem prod_axes (c z : ℕ) (t : Coord n) (f : ℝ → ℝ) :
    ∏ i : Axes n c z, f (axis t i) =
      (∏ i, (f (t i) * f (-t i)) ^ c) * f 0 ^ z := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Fintype.prod_prod_type,Fintype.prod_bool,axis,pm,ite_true,Bool.false_eq_true,
    ite_false,prod_const,card_univ,Fintype.card_fin]

/-- The factor on page 34 is taken once for each eigenvalue, with exponent -1/2. -/
def factor (a : ℝ) : ℝ := ((1 + a) / 2) ^ (-(1 / 2 : ℝ))

def eigenPsi [Fintype I] (a : I → ℝ) : ℝ := ∏ i, factor (a i)

private theorem half_exp (x : ℝ) :
    (1 + exp x) / 2 = cosh (x / 2) * exp (x / 2) := by
  rw [cosh_eq,div_mul_eq_mul_div,add_mul,← exp_add,← exp_add,neg_add_cancel,
    exp_zero,add_halves,add_comm]

theorem factor_pair (x : ℝ) :
    factor (exp x) * factor (exp (-x)) = (cosh (x / 2))⁻¹ := by
  rw [factor,factor,half_exp,half_exp,neg_div,cosh_neg]
  have h₁ := mul_pos (cosh_pos (x / 2)) (exp_pos (x / 2))
  have h₂ := mul_pos (cosh_pos (x / 2)) (exp_pos (-(x / 2)))
  rw [rpow_def_of_pos h₁,rpow_def_of_pos h₂,← exp_add,log_mul (cosh_pos _).ne'
    (exp_pos _).ne',log_mul (cosh_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
  convert exp_neg (log (cosh (x / 2))) |>.trans
    (congrArg Inv.inv (exp_log (cosh_pos (x / 2)))) using 2
  ring

theorem Spectrum.psi_eq [Fintype I] (s : Spectrum c z t a) : eigenPsi a = psi c t := by
  have he (i : I) : factor (a i) = factor (exp (axis t (s.enum i))) := by rw [s.value]
  unfold eigenPsi
  simp_rw [he]
  rw [Equiv.prod_comp s.enum (fun i ↦ factor (exp (axis t i))),prod_axes c z t
    (fun x ↦ factor (exp x))]
  simp only [factor_pair,exp_zero,show factor 1 = 1 by norm_num [factor],one_pow,mul_one,psi]
  apply prod_congr rfl
  intro i _
  rw [Real.rpow_neg (cosh_pos _).le,rpow_natCast,inv_pow]

end BMSZ.Analysis.Weights
