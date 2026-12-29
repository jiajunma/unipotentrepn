import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Two denominators in a normalizing ring -/

namespace BMSZ.AC.Saturation
open Module

theorem extend_value {P N M ι : Type} [CommRing P] [AddCommGroup N] [Module P N]
    [AddCommGroup M] [Module P M]
    (i : N →ₗ[P] M) (j : N →ₗ[P] (ι → P)) [DecompositionMonoid P]
    (hi : Function.Injective i) {f g : P} (hfg : IsRelPrime f g)
    (x : M) (m : ℕ) (a b : N) (ha : i a = f^m • x) (hb : i b = g^m • x) :
  ∃ v : ι → P, j a = f^m • v :=
  by
    have h : g ^ m • a = f ^ m • b := by
      apply hi
      rw [map_smul, map_smul, ha, hb, smul_comm]
    have hj : g ^ m • j a = f ^ m • j b := by
      simpa only [map_smul] using congrArg (fun z => j z) h
    have hcoord (r : ι) : g ^ m * j a r = f ^ m * j b r := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hj r
    have hd (r : ι) : f ^ m ∣ j a r := by
      apply (hfg.pow : IsRelPrime (f ^ m) (g ^ m)).dvd_of_dvd_mul_left
      exact ⟨j b r, hcoord r⟩
    choose v hv using hd
    refine ⟨v, ?_⟩
    funext r
    simpa only [Pi.smul_apply, smul_eq_mul] using hv r

theorem unique_value {P N M ι : Type} [CommRing P] [AddCommGroup N] [Module P N]
    [AddCommGroup M] [Module P M]
    (i : N →ₗ[P] M) (j : N →ₗ[P] (ι → P)) [IsDomain P]
    (hi : Function.Injective i) {f : P} (hf : f ≠ 0)
    (x : M) (v w : ι → P) (hv : ∃ (k : ℕ) (z : N), i z = f^k • x ∧ j z = f^k • v)
    (hw : ∃ (k : ℕ) (z : N), i z = f^k • x ∧ j z = f^k • w) :
  v = w :=
  by
    obtain ⟨m, a, ha, va⟩ := hv
    obtain ⟨n, b, hb, vb⟩ := hw
    have hab : f ^ n • a = f ^ m • b := by
      apply hi
      simp only [map_smul, ha, hb]
      exact smul_comm (f ^ n) (f ^ m) x
    have hjv : f ^ n • f ^ m • v = f ^ m • f ^ n • w := by
      simpa only [map_smul, va, vb] using congrArg (fun t => j t) hab
    have hvw : f ^ n • f ^ m • v = f ^ n • f ^ m • w :=
      hjv.trans (smul_comm (f ^ m) (f ^ n) w)
    funext r
    have hr := congrFun hvw r
    simp only [Pi.smul_apply, smul_eq_mul] at hr
    exact mul_left_cancel₀ (pow_ne_zero m hf) (mul_left_cancel₀ (pow_ne_zero n hf) hr)

theorem add_values {P N M ι : Type} [CommRing P] [AddCommGroup N] [Module P N]
    [AddCommGroup M] [Module P M]
    (i : N →ₗ[P] M) (j : N →ₗ[P] (ι → P)) (f : P) (x y : M) (v w : ι → P)
    (hv : ∃ (k : ℕ) (z : N), i z = f^k • x ∧ j z = f^k • v)
    (hw : ∃ (k : ℕ) (z : N), i z = f^k • y ∧ j z = f^k • w) :
  ∃ (k : ℕ) (z : N), i z = f^k • (x + y) ∧ j z = f^k • (v + w) :=
  by
    rcases hv with ⟨m, a, ha, va⟩
    rcases hw with ⟨n, b, hb, vb⟩
    refine ⟨m + n, f ^ n • a + f ^ m • b, ?_, ?_⟩
    · simp only [map_add, map_smul, ha, hb]
      calc
        f ^ n • (f ^ m • x) + f ^ m • (f ^ n • y)
            = f ^ m • (f ^ n • x) + f ^ m • (f ^ n • y) := by
              rw [smul_comm (f ^ n) (f ^ m) x]
        _ = f ^ m • (f ^ n • (x + y)) := by
              simp only [smul_add]
        _ = (f ^ m * f ^ n) • (x + y) := by
              rw [mul_smul]
        _ = f ^ (m + n) • (x + y) := by
              rw [pow_add]
    · simp only [map_add, map_smul, va, vb]
      calc
        f ^ n • (f ^ m • v) + f ^ m • (f ^ n • w)
            = f ^ m • (f ^ n • v) + f ^ m • (f ^ n • w) := by
              rw [smul_comm (f ^ n) (f ^ m) v]
        _ = f ^ m • (f ^ n • (v + w)) := by
              simp only [smul_add]
        _ = (f ^ m * f ^ n) • (v + w) := by
              rw [mul_smul]
        _ = f ^ (m + n) • (v + w) := by
              rw [pow_add]

theorem scale_value {P N M ι : Type} [CommRing P] [AddCommGroup N] [Module P N]
    [AddCommGroup M] [Module P M]
    (i : N →ₗ[P] M) (j : N →ₗ[P] (ι → P)) (f c : P) (x : M) (v : ι → P)
    (hv : ∃ (k : ℕ) (z : N), i z = f^k • x ∧ j z = f^k • v) :
  ∃ (k : ℕ) (z : N), i z = f^k • (c • x) ∧ j z = f^k • (c • v) :=
  by
    rcases hv with ⟨m, a, ha, va⟩
    refine ⟨m, c • a, ?_, ?_⟩
    · rw [map_smul, ha]
      exact smul_comm c (f ^ m) x
    · rw [map_smul, va]
      exact smul_comm c (f ^ m) v

end BMSZ.AC.Saturation
