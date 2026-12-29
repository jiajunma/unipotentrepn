import CombUnipotent.Annihilator.WallSeparation
import CombUnipotent.Annihilator.RootGeometry
import CombUnipotent.Annihilator.NaturalHighest

/-! # The positive integral roots at an arbitrary complex parameter -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- The positive roots integral at the parameter. -/
abbrev integralRoots (μ : B.Weight) := {a : R.positive // R.integral μ a.val}

variable (μ : B.Weight)

/-- The real coroot coordinate on a linear wall. -/
def realTest (a : R.integralRoots μ) (x : B.Weight) : ℝ :=
  (x (R.coroot a.val.val)).re

theorem integral_nonneg (hd : R.DominantWeight μ) (b : R.positive) (hb : R.integral μ b.val) :
    0 ≤ (μ (R.coroot b.val)).re := by
  obtain ⟨n,he⟩ := StringOperator.nonnegative_integral (μ (R.coroot b.val)) hb (hd _ b.prop)
  rw [he,Complex.natCast_re]
  exact Nat.cast_nonneg _

theorem realTest_pos (hr : R.RegularWeight μ) (hd : R.DominantWeight μ)
    (a : R.integralRoots μ) : 0 < R.realTest μ a μ := by
  apply (R.integral_nonneg μ hd a.val a.prop).lt_of_ne
  obtain ⟨m,hm⟩ := a.prop
  intro he
  rw [hm,Complex.intCast_re] at he
  have hm' : m = 0 := by exact_mod_cast he.symm
  exact hr _ a.val.prop (by simpa [hm'] using hm)

theorem realTest_separate (o : B.Weight) (ho : ∀ a, R.realTest μ a o ≠ 0) :
    Function.Injective (fun a x ↦ R.realTest μ a x / R.realTest μ a o) := by
  intro a b h
  let u := R.realTest μ a o
  let v := R.realTest μ b o
  obtain ⟨m, hm⟩ := R.root_integer a.val b.val
  obtain ⟨n, hn⟩ := R.root_integer b.val a.val
  have ha : 2 / u = (m : ℝ) / v := by
    simpa [u,v,realTest,R.pair _ a.val.prop,hm] using congrFun h a.val.val
  have hb : (n : ℝ) / u = 2 / v := by
    simpa [u,v,realTest,R.pair _ b.val.prop,hn] using congrFun h b.val.val
  have hp := RealWall.normal_product u v m n (ho _) (ho _) ha hb
  apply Subtype.ext
  by_contra hne
  apply R.product_ne_of_ne a.val b.val hne
  rw [hm,hn]
  have hmn : m*n = 4 := by exact_mod_cast hp
  exact_mod_cast hmn

end Flag.Roots
end BMSZ.Counting.Continuation.AV
