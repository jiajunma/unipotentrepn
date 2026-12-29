import CombUnipotent.Annihilator.MirrorValues
import CombUnipotent.Annihilator.NormalScale
import CombUnipotent.Annihilator.RootSeparation

/-! # Injectivity of the normalized tests on the affine root index set
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem wall_increment (t : ℝ) (a : R.positive × ℤ) (x : B.Weight) :
    R.wallValue t a x - R.wallValue t a 0 =
      (x (R.coroot a.1.val)).re + t * (x (R.coroot a.1.val)).im := by
  simp only [R.wallValue_eq, LinearMap.zero_apply, Complex.zero_re, Complex.zero_im]
  ring

theorem separate_walls (t : ℝ) (o : B.Weight) (ho : ∀ a, R.wallValue t a o ≠ 0) :
    Function.Injective (fun a x ↦ R.wallValue t a x / R.wallValue t a o) := by
  rintro ⟨a, k⟩ ⟨b, l⟩ he
  let u := R.wallValue t (a, k) o
  let v := R.wallValue t (b, l) o
  have h (x : B.Weight) : R.wallValue t (a, k) x / u = R.wallValue t (b, l) x / v :=
    congrFun he x
  have step (x : B.Weight) :
      ((x (R.coroot a.val)).re + t * (x (R.coroot a.val)).im) / u =
      ((x (R.coroot b.val)).re + t * (x (R.coroot b.val)).im) / v := by
    have hl := congrArg₂ (· - ·) (h x) (h 0)
    rw [← sub_div, ← sub_div, R.wall_increment, R.wall_increment] at hl
    exact hl
  obtain ⟨m, hm⟩ := R.root_integer a b
  obtain ⟨n, hn⟩ := R.root_integer b a
  have ha : 2 / u = (m : ℝ) / v := by
    simpa [R.pair _ a.prop, hm] using step a.val
  have hb : (n : ℝ) / u = 2 / v := by
    simpa [R.pair _ b.prop, hn] using step b.val
  have hp := RealWall.normal_product u v m n (ho _) (ho _) ha hb
  have hab : a = b := by
    by_contra hab
    apply R.product_ne_of_ne a b hab
    rw [hm, hn]
    have hmn : m * n = 4 := by exact_mod_cast hp
    exact_mod_cast hmn
  subst b
  have huv : u = v := by
    have h2 : 2 / u = 2 / v := by simpa [R.pair _ a.prop] using step a.val
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      ((div_eq_div_iff (ho _) (ho _)).mp h2).symm
  unfold u v at huv
  rw [R.wallValue_eq, R.wallValue_eq] at huv
  change (o (R.coroot a.val)).re + t * (o (R.coroot a.val)).im - (k : ℝ) =
    (o (R.coroot a.val)).re + t * (o (R.coroot a.val)).im - (l : ℝ) at huv
  have hkl : (k : ℝ) = l := by linarith
  have h' : k = l := by exact_mod_cast hkl
  rw [h']

end BMSZ.Counting.Continuation.AV.Flag.Roots
