import CombUnipotent.CountingProof.NeutralDefect
import CombUnipotent.Orbit.JordanSimilarity

/-! # Correcting a linear equivalence while preserving invertibility

The two intertwiners induce the same map on the successive quotients
of the image filtration on the kernel. This gives injectivity first
on the kernel, then on the whole space by nilpotence.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable {a : Module.End ℂ V} {b : Module.End ℂ W} {T U : V →ₗ[ℂ] W}

theorem injective_of_restriction (ha : IsNilpotent a)
    (ht : ∀ x, b (T x) = T (a x))
    (hk : ∀ x, a x = 0 → T x = 0 → x = 0) : Function.Injective T := by
  have h (r : ℕ) (x : V) (hx : (a^r) x = 0) (htx : T x = 0) : x = 0 := by
    induction r generalizing x with
    | zero => simpa using hx
    | succ r ih =>
      rw [pow_succ, Module.End.mul_eq_comp, comp_apply] at hx
      exact hk x (ih (a x) hx (by rw [← ht, htx, map_zero])) htx
  obtain ⟨r, hr⟩ := ha
  exact (injective_iff_map_eq_zero T).mpr fun x ↦ h r x (by rw [hr]; rfl)

theorem correction_injective (ha : IsNilpotent a) (hT : Function.Bijective T)
    (ht : ∀ x, b (T x) = T (a x))
    (hd : ∀ x, b (difference a b U x) = difference a b U (a x)) (c : ℂ) :
    Function.Injective (T - c • difference a b U) := by
  apply injective_of_restriction (b := b) ha
  · intro x
    rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, ht, hd]
    rfl
  intro x hx hk
  rw [LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hk
  have level (r : ℕ) : x ∈ LinearMap.range (a^r) := by
    induction r with
    | zero => exact ⟨x, by simp⟩
    | succ r ih =>
      have u : T x ∈ LinearMap.range (b^(r+1)) := by
        rw [hk]
        exact Submodule.smul_mem _ c (defect_level hd hx ih)
      obtain ⟨y, hy⟩ := u
      obtain ⟨z, rfl⟩ := hT.2 y
      exact ⟨z, hT.1 ((BMSZ.Orbit.HalfFlag.intertwine_pow (f := T) ht (r+1) z).symm.trans hy)⟩
  obtain ⟨r, hr⟩ := ha
  obtain ⟨y, hy⟩ := level r
  rw [hr, LinearMap.zero_apply] at hy
  exact hy.symm

theorem adjust_bijective [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (A : Triple V) (B : Triple W) (hT : Function.Bijective T)
    (ht : (onMaps A B).E T = 0) (r : ℕ) :
    Function.Bijective (⇑(adjust (onMaps A B) r T : V →ₗ[ℂ] W)) := by
  let C := onMaps A B
  have h : C.E T = 0 := ht
  have hu : C.E (C.F T) = C.H T := by rw [← C.ef, h, map_zero, sub_zero]
  have hd : C.E (C.E (C.F T)) = 0 := by
    have he := C.he T
    rw [h, map_zero, smul_zero, zero_sub, neg_eq_zero] at he
    rw [hu, he]
  have hi : Function.Injective (⇑(adjust C r T : V →ₗ[ℂ] W)) := by
    rw [adjust, ← hu]
    exact correction_injective (raising_nilpotent A) hT
      ((difference_zero A.E B.E T).mp h)
      ((difference_zero A.E B.E (C.E (C.F T))).mp hd) _
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective T hT).finrank_eq).mp hi⟩
end BMSZ.Counting.Neutral
