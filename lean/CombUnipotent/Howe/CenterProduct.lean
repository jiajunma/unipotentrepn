import CombUnipotent.Howe.CenterDomain
import CombUnipotent.Howe.JointActual
import CombUnipotent.Howe.WeylCenterTest

/-!
# Multiplicativity of the highest coefficient at central elements

After the Lie chart is identified, every highest functional
restricts to a character of the whole center. This uses the
ordered word calculation, independently of the chosen indices.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open Theory Theory.GoodOscillator Theory.Paper.Howe BMSZ.Howe.CenterTransfer
variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  {D : Directions S.G B} {v : Realization S D}
  {n : ℕ} {T : Triangle v.tangent n} {l : List ℂ}

theorem chart_domain (v : Realization S D) : NoZeroDivisors B := by
  let e := complexChart v
  have : NoZeroDivisors (AC.Symbols.algebra S.space) := matrix_domain S.space
  constructor
  intro x y h
  have he : e x * e y = 0 := by rw [← map_mul,h,map_zero]
  exact (eq_zero_or_eq_zero_of_mul_eq_zero he).imp
    (fun z ↦ e.injective (z.trans (map_zero e).symm))
    (fun z ↦ e.injective (z.trans (map_zero e).symm))

theorem highest_product {f : Dual ℂ B} (hf : Highest T l f)
    (z : Subalgebra.center ℂ B) (x : B) :
    f (x * z.val) = f x * f z.val := by
  let F := (f.comp (LinearMap.mulRight ℂ z.val) - f z.val • f).comp v.antipode.op
  have hF (y : B) : F y = f (v.antipode.op y * z.val) - f z.val * f (v.antipode.op y) := rfl
  have hz (y) := (Subalgebra.mem_center_iff.mp z.prop) y
  have he : F (v.antipode.op x) = 0 := by
    apply T.vanishing (fun _ hx _ hy ↦ v.tangent_bracket hx hy) v.tangent_generates
    · rw [hF,v.antipode.one,one_mul,hf.unit,mul_one,sub_self]
    · intro p y
      rw [hF,v.antipode.product,v.skew_tangent (T.pos p.prop),mul_neg,neg_mul,map_neg,map_neg,
        mul_assoc,hz p.val,← mul_assoc,hf.pos,hf.pos]
      ring
    · intro m y
      rw [hF,v.antipode.product,v.skew_tangent (T.neg m.prop),neg_mul,neg_mul,map_neg,map_neg,
        mul_assoc,hf.neg,hf.neg]
      ring
    intro t y hy
    rw [hF,sub_eq_zero] at hy
    rw [hF,v.antipode.product,v.skew_tangent (T.diag t.prop),mul_neg,neg_mul,map_neg,map_neg,
      mul_assoc,hz t.val,← mul_assoc,hf.shift,hf.shift,hy]
    ring
  rw [hF,involutive v.antipode,sub_eq_zero,mul_comm (f z.val)] at he
  exact he

theorem highest_of_projection (E : T.Evaluations l) : Highest T l E.forward :=
  ⟨E.first,E.pos,E.neg,E.shift⟩

end BMSZ.Howe.CenterIndex
