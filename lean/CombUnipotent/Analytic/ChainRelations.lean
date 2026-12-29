import CombUnipotent.Analytic.ChainSpace

/-! # String operators and the triple on the full product -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_shift_include {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m :
    ℕ) (i : Fin m) (x : Fin (i.val + 1) → H i.val) :
    chainShift H m (chainInclude H m i x) = chainInclude H m i (shift i.val x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [chainShift, chainInclude, LinearMap.coe_piMap, Pi.map_apply]
  · simp [chainShift, chainInclude, LinearMap.coe_piMap, Pi.map_apply, hj, Ne.symm hj]

theorem chain_weight_include {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m
    : ℕ) (i : Fin m) (x : Fin (i.val + 1) → H i.val) :
    chainWeight H m (chainInclude H m i x) = chainInclude H m i (neutral i.val x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [chainWeight, chainInclude, LinearMap.coe_piMap, Pi.map_apply]
  · simp [chainWeight, chainInclude, LinearMap.coe_piMap, Pi.map_apply,
      Pi.single_eq_of_ne, hj, Ne.symm hj, map_zero]

theorem chain_triple {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m : ℕ) :
    Triple (chainWeight H m) (chainShift H m) (chainDown H m) := by
  apply BMSZ.Orbit.triple_or_zero
  · intro x
    funext i
    exact StringSpace.ef (x i)
  · intro x
    funext i
    exact StringSpace.he (x i)
  · intro x
    funext i
    exact StringSpace.hf (x i)

theorem chain_weight_reflection {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V)
    (m : ℕ) (x : ChainSpace H m) (i : Fin m) (j : Fin (i.val+1)) :
    chainWeight H m x i j.rev = -(twice j : ℂ) • x i j.rev := by
  change (twice j.rev : ℂ) • x i j.rev = _
  rw [twice_rev j, Int.cast_neg]

theorem chain_shift_iterate {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m :
    ℕ) (x : ChainSpace H m) (k : ℕ) (i : Fin m) :
    (chainShift H m ^ k) x i = (shift i.val ^ k) (x i) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ' (chainShift H m) k, Module.End.mul_apply,
        pow_succ' (shift i.val) k, Module.End.mul_apply]
      change shift i.val ((chainShift H m ^ k) x i) =
        shift i.val ((shift i.val ^ k) (x i))
      exact congrArg (shift i.val) ih

theorem chain_product_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {H : ℕ → Submodule ℂ V} {m : ℕ} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) :
    finrank ℂ (ChainSpace H m) = finrank ℂ V := by
  have hrow : ∀ i : Fin m,
      finrank ℂ (Fin (i.val + 1) → H i.val) =
        (i.val + 1) * finrank ℂ (H i.val) := by
    intro i
    rw [Module.finrank_pi_fintype]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  calc
    finrank ℂ (ChainSpace H m) =
        ∑ i : Fin m, finrank ℂ (Fin (i.val + 1) → H i.val) := by
      rw [Module.finrank_pi_fintype]
    _ = ∑ i : Fin m, (i.val + 1) * finrank ℂ (H i.val) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrow i
    _ = ∑ i ∈ Finset.range m, (i + 1) * finrank ℂ (H i) := by
      simpa using Fin.sum_univ_eq_sum_range
        (fun i ↦ (i + 1) * finrank ℂ (H i)) m
    _ = finrank ℂ V := BMSZ.Orbit.Jordan.dimension hh ht

theorem chain_synthesis_injective_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] {T : Module.End ℂ V} {H : ℕ → Submodule ℂ V} {m : ℕ} (hh : ∀ i, Head T i (H i)) (ht : T ^
    m = 0) :
    Function.Injective (chainSynthesis H m T) ↔ Function.Surjective (chainSynthesis H m T) := by
  apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  calc
    finrank ℂ (ChainSpace H m) =
        ∑ i : Fin m, (i.val + 1) * finrank ℂ (H i.val) := by
      simp only [ChainSpace, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    _ = ∑ i ∈ Finset.range m, (i + 1) * finrank ℂ (H i) := by
      exact Fin.sum_univ_eq_sum_range (fun i ↦ (i + 1) * finrank ℂ (H i)) m
    _ = finrank ℂ V := BMSZ.Orbit.Jordan.dimension hh ht

theorem chain_down_include {V : Type*} [AddCommGroup V] [Module ℂ V] (H : ℕ → Submodule ℂ V) (m :
    ℕ) (i : Fin m) (x : Fin (i.val + 1) → H i.val) :
    chainDown H m (chainInclude H m i x) = chainInclude H m i (lowering i.val x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [chainDown, chainInclude, LinearMap.coe_piMap, Pi.map_apply]
  · simp [chainDown, chainInclude, LinearMap.coe_piMap, Pi.map_apply, hj, Ne.symm hj]

end BMSZ.Counting.Analytic
