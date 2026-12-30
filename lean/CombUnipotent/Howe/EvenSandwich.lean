import CombUnipotent.Howe.WeylMultiply

/-! # Two commutators in an ideal of the quadratic operators -/

noncomputable section
namespace BMSZ.Howe.CCR
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E} (a : CCR B D)
  {S : Subalgebra ℂ D} {J : Submodule ℂ D} {v : D}
  (pair : ∀ x y, ∀ u ∈ S, a.gen x * u * a.gen y ∈ S)
  (hl : ∀ u ∈ S, ∀ w ∈ J, u*w ∈ J)
  (hr : ∀ w ∈ J, ∀ u ∈ S, w*u ∈ J)

def Sandwiched (J : Submodule ℂ D) (v : D) : Prop :=
  v ∈ J ∧ ∀ x y, a.gen x * v * a.gen y ∈ J

include pair hl hr

theorem sandwiched_square (hv : v ∈ J) (hs : v ∈ S) (x : E) :
    a.Sandwiched J ((v * a.gen x)^2) := by
  rw [sq]
  constructor
  · simpa only [mul_assoc] using hr v hv _ (pair x x v hs)
  intro y z
  have h : a.gen x * a.gen z ∈ S := by simpa using pair x z 1 S.one_mem
  simpa only [mul_assoc] using hr _ (hl _ (pair y x v hs) _ hv) _ h

theorem sandwiched_twice (hv : a.Sandwiched J v) (x : E) :
    a.Sandwiched J (a.delta x (a.delta x v)) := by
  have l (y z : E) : a.gen y * a.gen z ∈ S := by simpa using pair y z 1 S.one_mem
  have lf (y : E) : a.gen y * a.delta x v ∈ J := by
    rw [delta_apply,mul_sub,← mul_assoc,← mul_assoc]
    exact J.sub_mem (hl _ (l y x) _ hv.1) (hv.2 y x)
  have rt (y : E) : a.delta x v * a.gen y ∈ J := by
    rw [delta_apply,sub_mul,mul_assoc v]
    exact J.sub_mem (hv.2 x y) (hr _ hv.1 _ (l x y))
  constructor
  · exact J.sub_mem (lf x) (rt x)
  intro y z
  rw [delta_apply,mul_sub,sub_mul]
  simpa only [mul_assoc] using J.sub_mem (hl _ (l y x) _ (rt z)) (hr _ (lf y) _ (l x z))

theorem sandwiched_power (hv : a.Sandwiched J v) (x : E) (n : ℕ) :
    a.Sandwiched J ((a.delta x ^ (n*2)) v) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm,pow_add,sq (a.delta x),mul_apply_eq_comp,mul_apply_eq_comp]
    exact a.sandwiched_twice pair hl hr ih x

end BMSZ.Howe.CCR
