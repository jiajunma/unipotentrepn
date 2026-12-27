import CombUnipotent.Analysis.IntegralMarkActive

/-! # Genuine and ordinary determinant normalizations on the two covers -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}

variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}

/-- The two characters in Section 4.3 with the target sign from Lemma 8.23.
η and ν are the half-determinants on a metaplectic source or target,
respectively, and are trivial on a linear group. -/
structure Vacuum (s : Cover G D) (t : Cover H C) (γ : RootType) (w z : Signs)
    (η : G →* ℂ) (ν : H →* ℂ) : Prop where
  left : ∀ i,
    if γ = .C ∨ γ = .M then s.vacuum i = 1 ∧ η i = 1
    else if γ = .D then s.vacuum i = gradeDet D (s.rep i) 1 ^ (((z.1:ℤ)-z.2)/2) ∧ η i = 1
    else s.vacuum i = η i ^ ((z.1:ℤ)-z.2) ∧ η i ^ 2 = gradeDet D (s.rep i) 1
  right : ∀ k,
    if γ = .C ∨ γ = .M then
      if γ = .M then t.vacuum k = ν k ^ (-((w.1:ℤ)-w.2)) ∧ ν k ^ 2 = gradeDet C (t.rep k) 1
      else t.vacuum k = gradeDet C (t.rep k) 1 ^ (-(((w.1:ℤ)-w.2)/2)) ∧ ν k = 1
    else t.vacuum k = 1 ∧ ν k = 1
  odd_source : γ = .M → ((w.1:ℤ)-w.2) % 2 = 1
  odd_target : γ = .Bplus ∨ γ = .Bminus → ((z.1:ℤ)-z.2) % 2 = 1

theorem char_nonzero {H : Type*} [Group H] (c : H →* ℂ) (k : H) : c k ≠ 0 :=
  isUnit_iff_ne_zero.mp ((Group.isUnit k).map c)

theorem half_add {x : ℂ} (hx : x ≠ 0) {d : ℤ} (hd : d % 2 = 1) :
    x ^ d * x = (x^2)^((d+1)/2) := by
  calc
    _ = x ^ (d+1) := by rw [zpow_add₀ hx,zpow_one]
    _ = x ^ (2*((d+1)/2)) := by congr 1; omega
    _ = _ := by rw [zpow_mul,zpow_ofNat]

theorem half_sub {x : ℂ} (hx : x ≠ 0) {d : ℤ} (hd : d % 2 = 1) :
    x ^ (-d) = x * (x^2)^(-((d+1)/2)) := by
  rw [zpow_neg,zpow_neg,← half_add hx hd,mul_inv,mul_comm (x^d)⁻¹,
    ← mul_assoc,mul_inv_cancel₀ hx,one_mul]

namespace Vacuum

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable (v : Vacuum s t γ w z η ν)
include v

theorem bd (hb : ¬ (γ = .C ∨ γ = .M)) (i : G) :
    s.vacuum i * η i = gradeDet D (s.rep i) 1 ^ (bdExponent γ z.1 z.2) := by
  have h := v.left i
  rw [ite_eq_right hb] at h
  unfold bdExponent
  split
  next hd =>
    rw [ite_eq_left hd] at h
    rw [h.1,h.2,mul_one]
  next hd =>
    rw [ite_eq_right hd] at h
    have hz : γ = .Bplus ∨ γ = .Bminus := by cases γ <;> simp_all
    rw [h.1,half_add (char_nonzero η i) (v.odd_target hz),h.2]

theorem cm (hc : γ = .C ∨ γ = .M) (k : H) :
    t.vacuum k = ν k * gradeDet C (t.rep k) 1 ^ (-(γ.cmExponent (intPair w))) := by
  have h := v.right k
  rw [ite_eq_left hc] at h
  unfold RootType.cmExponent intPair
  split
  next hm =>
    rw [ite_eq_left hm] at h
    rw [h.1,half_sub (char_nonzero ν k) (v.odd_source hm),h.2]
  next hm =>
    rw [ite_eq_right hm] at h
    rw [h.1,h.2,one_mul]

theorem inactive_bd (hb : ¬ (γ = .C ∨ γ = .M)) (k : H) :
    t.vacuum k = 1 ∧ ν k = 1 := by
  have h := v.right k
  rwa [ite_eq_right hb] at h

theorem inactive_cm (hc : γ = .C ∨ γ = .M) (i : G) :
    s.vacuum i = 1 ∧ η i = 1 := by
  have h := v.left i
  rwa [ite_eq_left hc] at h

end Vacuum

end BMSZ.ClassicalSpace.PolarOrbit
