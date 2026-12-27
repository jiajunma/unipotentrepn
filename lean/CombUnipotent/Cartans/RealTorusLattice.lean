import CombUnipotent.Cartans.RealTorusPullback
import CombUnipotent.Cartans.RealParameterSigns

/-! # Conjugation of algebraic and real torus characters -/

noncomputable section

namespace BMSZ.Counting.RealTorus
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Lines
open CartanB (lattice unitSign unitSign_val)
variable {t s r : ℕ} {A : Type} {q : SignedPerm (Axes t s r A)}

theorem eval_pull (h : RealLines (onLines q)) (z : Diagonal t s r A)
    (i : Axes t s r A) (n : ℤ) :
    eval (pull q h z) i ^ n =
      eval z (q.π i) ^ ((unitSign q (q.π i)).val * n) := by
  have hv : ((unitSign q (q.π i)).val : ℂ) = q.ε i := by
    rw [unitSign_val,inv_sign]
    simp
  change z.val (onLines q (i,false)) ^ n = _
  rcases q.signs i with hq|hq
  · have he : (unitSign q (q.π i)).val = 1 := by exact_mod_cast hv.trans hq
    rw [onLines_apply,he,hq,ite_eq_left rfl,one_mul]
    rfl
  · have he : (unitSign q (q.π i)).val = -1 := by exact_mod_cast hv.trans hq
    rw [onLines_apply,hq,ite_eq_right (by norm_num),he,neg_one_mul]
    change z.val (q.π i,true) ^ n = _
    rw [reciprocal,inv_zpow,zpow_neg]

theorem pull_algebraic [Fintype A] (h : RealLines (onLines q)) (n : Axes t s r A → ℤ) :
    (algebraic n).comp (pull q h) = algebraic (lattice (Equiv.refl _) q n) := by
  apply MonoidHom.ext
  intro z
  change (∏ i, eval (pull q h z) i ^ n i) =
    ∏ i, eval z i ^ lattice (Equiv.refl _) q n i
  rw [← Equiv.prod_comp q.π (fun i ↦ eval z i ^ lattice (Equiv.refl _) q n i)]
  refine prod_congr rfl (fun i _ ↦ ?_)
  rw [CartanB.Langlands.lattice_apply]
  exact eval_pull h z i _

theorem pull_twice (q : SignedPerm (Axes t s r A)) (n : Axes t s r A → ℤ) :
    lattice (Equiv.refl _) q (twice n) = twice (lattice (Equiv.refl _) q n) := by
  funext i
  change _ * (2 * n _) = 2 * (_ * n _)
  rw [mul_left_comm]

end BMSZ.Counting.RealTorus
