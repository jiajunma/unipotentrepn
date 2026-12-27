import CombUnipotent.Analysis.IntegralInfinitesimalComposition
import CombUnipotent.Analysis.IntegralInfinitesimalRank
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Testing derivatives by quadratic arcs in an affine space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {ι : Type*} {x v : ι → ℂ} {L : MvPolynomial ι ℂ → ℂ}

def arc (x v w : ι → ℂ) (i : ι) : MvPolynomial Unit ℂ :=
  C (x i) + X () * C (v i) + X () * (X () * C (w i))

theorem eval_arc (x v w : ι → ℂ) (z : Unit → ℂ) (i : ι) :
    eval z (arc x v w i) = (x + z () • v + z ()^2 • w) i := by
  simp only [arc,map_add,eval_C,map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_two,
    mul_assoc]

theorem direction_arc {p : MvPolynomial ι ℂ} {w : ι → ℂ}
    (h : ∀ t : ℂ, eval (x + t • v + t^2 • w) p = 0) : direction x v p = 0 := by
  have hz : aeval (arc x v w) p = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [eval_substitution _ (eval_arc x v w z),h,map_zero]
  have ht := jet_direction (0 : Unit → ℂ) (fun _ ↦ 1)
  have he : Jet x v (fun p ↦ direction 0 (fun _ : Unit ↦ 1) (aeval (arc x v w) p)) := by
    refine ht.substitute _ ?_ ?_
    · intro i
      rw [eval_arc]
      simp
    intro i
    simp only [arc,ht.add,ht.const,ht.mul,ht.coord,map_mul,eval_C,eval_X,Pi.zero_apply,zero_mul,
      mul_one,zero_add,add_zero]
  simp only [(jet_direction x v).ext he,hz,ht.zero]

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
