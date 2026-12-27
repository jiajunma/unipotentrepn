import CombUnipotent.Cartans.RealTorusCharacters

/-! # Integral characters on the real matrix torus and their differential -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines Complex
variable {t s r : ℕ} {A : Type} [Fintype A]

/-- The restriction of an algebraic character of the complex diagonal group. -/
def algebraic (n : Axes t s r A → ℤ) : Diagonal t s r A →* ℂ where
  toFun z := ∏ i, eval z i ^ n i
  map_one' := by simp [eval_one]
  map_mul' x y := by simp [eval_mul,mul_zpow,prod_mul_distrib]

theorem algebraic_zero : algebraic (0 : Axes t s r A → ℤ) = 1 := by
  apply MonoidHom.ext
  intro z
  simp [algebraic]

theorem algebraic_add (n m : Axes t s r A → ℤ) :
    algebraic (n+m) = algebraic n * algebraic m := by
  apply MonoidHom.ext
  intro z
  change (∏ i, eval z i ^ (n i + m i)) = (∏ i, eval z i ^ n i) * ∏ i, eval z i ^ m i
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ zpow_add₀ (eval_ne z i) _ _

theorem algebraic_signs (n : Axes t s r A → ℤ) (x : A → ℤˣ) :
    algebraic n (signs t s r x) = ∏ a, ((x a).val : ℂ) ^ n (inr (inr a)) := by
  simp [algebraic,eval,signs,Axes,Fintype.prod_sum_type,splitSigns]

def twice (n : Axes t s r A → ℤ) (i : Axes t s r A) := 2 * n i

theorem algebraic_diff (n : Axes t s r A → ℤ) :
    Differential (algebraic n) (twice n) := by
  rw [differential_iff]
  intro v
  change (∏ i, eval (exponential v) i ^ n i) = _
  rw [pairing,Complex.exp_sum]
  refine prod_congr rfl (fun i _ ↦ ?_)
  rw [eval_exp,← exp_intCast_mul,twice,Int.cast_mul,Int.cast_ofNat]
  congr 1
  ring

theorem Differential.mul {χ ψ : Diagonal t s r A →* ℂ} {w u : Axes t s r A → ℤ}
    (hx : Differential χ w) (hy : Differential ψ u) :
    Differential (χ*ψ) (w+u) := by
  rw [differential_iff] at *
  intro v
  rw [MonoidHom.mul_apply,hx,hy,← Complex.exp_add]
  congr 1
  simp [pairing,add_div,add_mul,sum_add_distrib]

theorem Differential.translate {χ : Diagonal t s r A →* ℂ} {w : Axes t s r A → ℤ}
    (hx : Differential χ w) (n : Axes t s r A → ℤ) :
    Differential (χ * algebraic n) (w + twice n) := hx.mul (algebraic_diff n)

end BMSZ.Counting.RealTorus
