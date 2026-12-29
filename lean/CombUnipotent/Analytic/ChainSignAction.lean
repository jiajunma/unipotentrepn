import CombUnipotent.Analytic.ChainSigns
import CombUnipotent.Analytic.ChainCoordinates

/-! # The sign involution on the product of Jordan strings -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_sign_involution {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m
    : ℕ) :
    Function.Involutive (chainSign H m) := by
  intro x
  funext i
  change (-1 : ℂ) ^ i.val • ((-1 : ℂ) ^ i.val • x i) = x i
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem chain_sign_automorphism {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V)
    (m : ℕ) :
    Function.Bijective (chainSign H m) := by
  refine Function.Involutive.bijective ?_
  intro x
  funext i
  change (-1 : ℂ) ^ i.val • ((-1 : ℂ) ^ i.val • x i) = x i
  rw [smul_smul, ← mul_pow]
  simp

theorem chain_sign_brackets {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m :
    ℕ) (x : ChainSpace H m) :
    chainSign H m (chainWeight H m x) = chainWeight H m (chainSign H m x) ∧ chainSign H m
      (chainShift H m x) = chainShift H m (chainSign H m x) ∧ chainSign H m (chainDown H m x) =
      chainDown H m (chainSign H m x) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    change (-1 : ℂ) ^ i.val • neutral (V := H i.val) i.val (x i) =
      neutral (V := H i.val) i.val ((-1 : ℂ) ^ i.val • x i)
    exact ((neutral (V := H i.val) i.val).map_smul ((-1 : ℂ) ^ i.val) (x i)).symm
  · funext i
    change (-1 : ℂ) ^ i.val • shift (V := H i.val) i.val (x i) =
      shift (V := H i.val) i.val ((-1 : ℂ) ^ i.val • x i)
    exact ((shift (V := H i.val) i.val).map_smul ((-1 : ℂ) ^ i.val) (x i)).symm
  · funext i
    change (-1 : ℂ) ^ i.val • lowering (V := H i.val) i.val (x i) =
      lowering (V := H i.val) i.val ((-1 : ℂ) ^ i.val • x i)
    exact ((lowering (V := H i.val) i.val).map_smul ((-1 : ℂ) ^ i.val) (x i)).symm

theorem chain_row_decomposition {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V)
    (m : ℕ) (x : ChainSpace H m) :
    x = ∑ i : Fin m, chainInclude H m i (x i) := by
  classical
  funext i
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [chainInclude]
  · intro j _ hji
    have hji' : i ≠ j := fun h => hji h.symm
    simp [chainInclude, hji, hji']
  · simp

theorem chain_slot_decomposition {V : Type*} [AddCommGroup V] [Module ℂ V] (n : ℕ) (x : Fin (n+1)
    → V) :
    x = ∑ j : Fin (n+1), slot j (x j) := by
  classical
  funext j
  rw [Finset.sum_apply]
  have hsum : (∑ k : Fin (n + 1), slot k (x k) j) = slot j (x j) j := by
    refine Finset.sum_eq_single j ?_ ?_
    · intro k _ hne
      simp [slot, Pi.single_eq_of_ne, hne, Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [hsum]
  simp [slot]

theorem chain_slot_ext {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m : ℕ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (A B : ChainSpace H m →ₗ[ℂ] W) (h : ∀ (i : Fin m) (j
    : Fin (i.val+1)) (v : H i.val), A (chainInclude H m i (slot j v)) = B (chainInclude H m i
    (slot j v))) :
    A = B := by
  classical
  apply LinearMap.ext
  intro x
  have hx : x = ∑ i : Fin m, chainInclude H m i (x i) := by
    funext i
    rw [Finset.sum_apply]
    have hs :
        (∑ b : Fin m, chainInclude H m b (x b) i) =
          chainInclude H m i (x i) i := by
      apply Finset.sum_eq_single i
      · intro b hb hbi
        simp [chainInclude, hbi, Ne.symm hbi]
      · intro hi
        simp at hi
    calc
      x i = chainInclude H m i (x i) i := by simp [chainInclude]
      _ = ∑ b : Fin m, chainInclude H m b (x b) i := hs.symm
  have hrow (i : Fin m) :
      A (chainInclude H m i (x i)) = B (chainInclude H m i (x i)) := by
    have hy : x i = ∑ j : Fin (i.val + 1), slot j (x i j) := by
      funext j
      rw [Finset.sum_apply]
      have hs :
          (∑ b : Fin (i.val + 1), (slot b (x i b)) j) =
            (slot j (x i j)) j := by
        apply Finset.sum_eq_single j
        · intro b hb hbj
          simp [slot, hbj, Ne.symm hbj]
        · intro hj
          simp at hj
      calc
        (x i) j = (slot j (x i j)) j := by simp [slot]
        _ = ∑ b : Fin (i.val + 1), (slot b (x i b)) j := hs.symm
    calc
      A (chainInclude H m i (x i)) =
          A (chainInclude H m i
            (∑ j : Fin (i.val + 1), slot j (x i j))) :=
        congrArg (fun z => A (chainInclude H m i z)) hy
      _ = ∑ j : Fin (i.val + 1),
            A (chainInclude H m i (slot j (x i j))) := by
        simp only [map_sum]
      _ = ∑ j : Fin (i.val + 1),
            B (chainInclude H m i (slot j (x i j))) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact h i j (x i j)
      _ = B (chainInclude H m i
            (∑ j : Fin (i.val + 1), slot j (x i j))) := by
        simp only [map_sum]
      _ = B (chainInclude H m i (x i)) :=
        congrArg (fun z => B (chainInclude H m i z)) hy.symm
  calc
    A x = A (∑ i : Fin m, chainInclude H m i (x i)) :=
      congrArg (fun z => A z) hx
    _ = ∑ i : Fin m, A (chainInclude H m i (x i)) := by
      simp only [map_sum]
    _ = ∑ i : Fin m, B (chainInclude H m i (x i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrow i
    _ = B (∑ i : Fin m, chainInclude H m i (x i)) := by
      simp only [map_sum]
    _ = B x := congrArg (fun z => B z) hx.symm

theorem chain_slot_spans {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m : ℕ)
    (P : Submodule ℂ (ChainSpace H m)) (hp : ∀ (i : Fin m) (j : Fin (i.val+1)) (v : H i.val),
    chainInclude H m i (slot j v) ∈ P) :
    P = ⊤ := by
  classical
  apply top_unique
  intro x hx
  have hx' : (∑ i : Fin m, chainInclude H m i (x i)) = x := by
    funext i
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [chainInclude]
    · intro k hk hki
      have hik : i ≠ k := Ne.symm hki
      simp [chainInclude, Pi.single_apply, hki, hik]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  rw [← hx']
  apply P.sum_mem
  intro i hi
  have hi_dec : x i = ∑ j : Fin (i.val + 1), slot j (x i j) := by
    symm
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [slot]
    · intro k hk hkj
      have hjk : j ≠ k := Ne.symm hkj
      simp [slot, Pi.single_apply, hkj, hjk]
    · intro h
      exact (h (Finset.mem_univ j)).elim
  rw [hi_dec, map_sum]
  apply P.sum_mem
  intro j hj
  exact hp i j (x i j)

theorem chain_sign_include {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m :
    ℕ) (i : Fin m) (x : Fin (i.val+1) → H i.val) :
    chainSign H m (chainInclude H m i x) = (-1 : ℂ)^i.val • chainInclude H m i x := by
  funext j
  change (-1 : ℂ) ^ j.val • chainInclude H m i x j =
    (-1 : ℂ) ^ i.val • chainInclude H m i x j
  by_cases hj : j = i
  · subst j
    rfl
  · have hz : chainInclude H m i x j = 0 := by
      simp [chainInclude, hj, Ne.symm hj]
    rw [hz, smul_zero, smul_zero]

theorem chain_slot_detects_scalar {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ
    V) (m : ℕ) (s : ℂ) :
    (∀ x, chainSign H m x = s • x) ↔ ∀ i : Fin m, H i.val ≠ ⊥ → (-1 : ℂ)^i.val = s := by
  constructor
  · intro h i hi
    obtain ⟨v, hv, hv0⟩ := (H i.val).ne_bot_iff.mp hi
    let w : H i.val := ⟨v, hv⟩
    have hw : w ≠ 0 := by
      intro he
      exact hv0 (congrArg Subtype.val he)
    let x : ChainSpace H m := chainInclude H m i (fun _ ↦ w)
    have he := congrArg (fun y : ChainSpace H m ↦ y i 0) (h x)
    change (-1 : ℂ) ^ i.val • x i 0 = s • x i 0 at he
    have hx : x i 0 = w := by
      simp [x, chainInclude]
    rw [hx] at he
    exact smul_left_injective ℂ hw he
  · intro h x
    funext i
    change (-1 : ℂ) ^ i.val • x i = s • x i
    by_cases hbot : H i.val = ⊥
    · have hx : x i = 0 := by
        funext j
        apply Subtype.ext
        exact (hbot.le : H i.val ≤ ⊥) (x i j).property
      rw [hx, smul_zero, smul_zero]
    · rw [h i hbot]

end BMSZ.Counting.Analytic
