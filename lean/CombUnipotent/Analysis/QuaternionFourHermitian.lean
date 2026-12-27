import CombUnipotent.Analysis.PrincipalWittDatum

/-! # Quaternionic Hermitian forms on a real Witt datum -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Datum X}

/-- The inner product is conjugate linear on the left and quaternionic
linear on the right. Its real part is the Euclidean scalar product. -/
structure Hermitian (A : Datum X) where
  h : X → X → Quat
  re : ∀ x y, (h x y).1.re = A.dot x y
  flip : ∀ x y, h y x = adj (h x y)
  add : ∀ x y z, h x (y+z) = h x y + h x z
  smul : ∀ x y (t : ℝ), h x (t • y) = t • h x y
  right : ∀ x y q, h x (A.R q y) = mul (h x y) q
  iso : ∀ x y, h (A.J x) (A.J y) = h x y

namespace Hermitian

theorem size_zero {q : Quat} (h : size q = 0) : q = 0 := by
  unfold size at h
  exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖q.2‖] : ‖q.1‖ = 0))
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖q.1‖] : ‖q.2‖ = 0))

theorem test {p q : Quat} (h : ∀ u, (mul p u).1.re = (mul q u).1.re) : p = q := by
  have he := h (adj (p-q))
  have h₁ : (mul (p-q) (adj (p-q))).1.re = 0 := by
    rw [sub_eq_add_neg p q,mul_add_left,mul_neg_left]
    rw [sub_eq_add_neg p q] at he
    simp [he]
  rw [QMat.mul_adj] at h₁
  exact sub_eq_zero.mp (size_zero (by simpa only [center,Complex.ofReal_re] using h₁))

variable (H : Hermitian A)

theorem null (x y : X) (h : ∀ q, A.dot x (A.R q y) = 0) : H.h x y = 0 := by
  refine test fun q ↦ ?_
  rw [← H.right,H.re,h,QMat.zero_mul]
  rfl

theorem self (x : X) : H.h x x = center (A.dot x x) := by
  rw [← H.re]
  exact (QMat.self_adj (H.flip x x).symm).symm

theorem left (x y : X) (q : Quat) : H.h (A.R q x) y = mul (adj q) (H.h x y) := by
  rw [H.flip y,H.right,adj_mul,← H.flip]

theorem left_add (x y z : X) : H.h (x+y) z = H.h x z + H.h y z := by
  rw [H.flip z,H.add,adj_add,← H.flip,← H.flip]

theorem neg (x y : X) : H.h x (-y) = -H.h x y := by
  simpa only [neg_one_smul] using H.smul x y (-1)

theorem left_neg (x y : X) : H.h (-x) y = -H.h x y := by
  rw [H.flip y,H.neg,show ∀ a, adj (-a) = -adj a from fun a ↦ by simp [adj],← H.flip]

theorem sub (x y z : X) : H.h x (y-z) = H.h x y - H.h x z := by
  rw [sub_eq_add_neg,H.add,H.neg,sub_eq_add_neg]

theorem left_sub (x y z : X) : H.h (x-y) z = H.h x z - H.h y z := by
  rw [sub_eq_add_neg,H.left_add,H.left_neg,sub_eq_add_neg]

theorem zero (x : X) : H.h x 0 = 0 := by
  simpa only [zero_smul] using H.smul x x 0

theorem zero_left (x : X) : H.h 0 x = 0 := by rw [H.flip x,H.zero,QMat.adj_zero]

theorem positive {x : X} (he : H.h x x = 0) : x = 0 := by
  by_contra hn
  have ht := A.pos x hn
  rw [← H.re,he] at ht
  exact lt_irrefl (0:ℝ) ht

theorem ext {x y : X} (h : ∀ z, H.h z x = H.h z y) : x = y := by
  apply sub_eq_zero.mp
  apply H.positive
  rw [H.sub,h,sub_self]

theorem skew (x y : X) : H.h (A.J x) y = -H.h x (A.J y) := by
  rw [← H.iso x (A.J y),A.sq,H.neg,neg_neg]

include H in
theorem R_e (x : X) : A.R e x = x :=
  H.ext fun y ↦ by rw [H.right,mul_e]

include H in
theorem R_zero (x : X) : A.R 0 x = 0 :=
  H.ext fun y ↦ by rw [H.right,QMat.mul_zero,H.zero]

include H in
theorem R_add (p q : Quat) (x : X) : A.R (p+q) x = A.R p x + A.R q x :=
  H.ext fun y ↦ by rw [H.right,H.add,H.right,H.right,mul_add_right]

include H in
theorem R_scale (a : ℝ) (q : Quat) (x : X) : A.R (a • q) x = a • A.R q x :=
  H.ext fun y ↦ by rw [H.right,H.smul,H.right,mul_smul_right]

include H in
theorem R_neg (p : Quat) (x : X) : A.R (-p) x = - A.R p x := by
  simpa only [neg_one_smul] using H.R_scale (-1) p x

include H in
theorem R_mul (p q : Quat) (x : X) : A.R p (A.R q x) = A.R (mul q p) x :=
  H.ext fun y ↦ by rw [H.right,H.right,H.right,mul_assoc']

include H in
theorem R_J (q : Quat) (x : X) : A.J (A.R q x) = A.R q (A.J x) := by
  apply H.ext
  intro z
  have e₁ := congrArg Neg.neg (H.skew z (A.R q x))
  have e₂ := H.skew z x
  rw [neg_neg] at e₁
  rw [← e₁,H.right,H.right,e₂,mul_neg_left,neg_neg]

theorem compact (k : A.K) (x y : X) : H.h (k.val x) (k.val y) = H.h x y := by
  apply test
  intro q
  rw [← H.right,← H.right,H.re,H.re,← A.comm,(A.mem_K k.val).mp k.property]

end Hermitian
end BMSZ.Analysis.Principal.Model.Witt
