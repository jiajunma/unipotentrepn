import CombUnipotent.CrossAction.CanonicalDifference

/-! # An eigenvalue condition on the unseen part of a bar column -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open LaurentPolynomial (invert)
open Table

variable {A B I : Type} [Fintype A] [Fintype B]
    {H : I → A → A → Ring} {K : I → B → B → Ring}
    {m : A ↪ B} {b : Table A} {t : Table B}

namespace Matched
variable (a : Matched m b t H K)
include a

theorem on_span {U : Set A} (hi : ∀ i ∈ U, diff m b t (seed i) = 0)
    {x : A → Ring} (hx : Reached H U x) : diff m b t x = 0 := by
  induction hx with
  | zero =>
    have hz : place m 0 = 0 := place_ext m _ _ (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [diff,bar_zero,hz,bar_zero,sub_zero]
  | start i hu => exact hi i hu
  | add _ _ f g => rw [diff_add,f,g,zero_add]
  | scale c _ f => rw [diff_smul,f,smul_zero]
  | cancel c hc _ f =>
    rw [diff_smul] at f
    ext i : 1
    have e := congrFun f i
    simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left ((map_ne_zero_iff invert invert.injective).mpr hc)
  | move i _ f =>
    rw [a.move,f]
    ext j : 1
    simp [act]

theorem eigen {U : Set A} (hi : ∀ i ∈ U, diff m b t (seed i) = 0)
    {s : I} {i : A} {c : Ring} (h : Reached H U (H s i - c • seed i)) :
    act (K s) (diff m b t (seed i)) = invert c • diff m b t (seed i) := by
  have e := a.on_span hi h
  rw [diff_sub,diff_smul,← act_on_seed (H s) i,a.move] at e
  exact sub_eq_zero.mp e

end Matched

/-- Compare the diagonal with the required eigenvalue, after all
other entries contributing to this coordinate have vanished. -/
theorem clear_row {k : B → B → Ring} {x : B → Ring} {c : Ring}
    (e : act k x = c • x) {j : B} (p : k j j ≠ c)
    (h : ∀ l, k l j ≠ 0 → l ≠ j → x l = 0) : x j = 0 := by
  have v := congrFun e j
  rw [act,sum_eq_single j,Pi.smul_apply,smul_eq_mul] at v
  · have u : (k j j - c) * x j = 0 := by rw [sub_mul,mul_comm _ (x j),v,sub_self]
    exact (mul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr p)
  · intro l _ hl
    by_cases z : k l j = 0
    · rw [z,mul_zero]
    rw [h l z hl,zero_mul]
  simp

end Canonical

end BMSZ.Counting.CrossAction
