import CombUnipotent.Analytic.ChainHom
import CombUnipotent.Analytic.ChainRankProfile

/-! # Dimension of the full space of intertwiners -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_intertwiner_dimension {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T : Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (U : Module.End ℂ W) :
    finrank ℂ (ker (Neutral.difference T U)) = (∑ i ∈ Finset.range m, column T i * column U i)
      := by
  choose H hh using (fun i => Jordan.exists_head T i)
  exact ((chainHomEquiv hh ht U).finrank_eq.trans (chain_value_dimension H m U)).trans
    (chain_head_dimension_sum ht hh U)

theorem chain_intertwiner_rows {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (U : Module.End ℂ W) :
    finrank ℂ (ker (Neutral.difference T U)) = ∑ i ∈ Finset.range m, finrank ℂ (H i) * finrank ℂ
      (ker (U ^ (i+1))) := by
  exact (chainHomEquiv hh ht U).finrank_eq.trans (chain_value_dimension H m U)

theorem chain_intertwiner_cap {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {T
    : Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (U : Module.End ℂ W) :
    finrank ℂ (ker (Neutral.difference T U)) ≤ finrank ℂ V * finrank ℂ (ker U) := by
  choose H hh using fun i => Jordan.exists_head T i
  calc
    finrank ℂ (ker (Neutral.difference T U)) =
        ∑ i ∈ Finset.range m, column T i * column U i :=
      ((chainHomEquiv hh ht U).finrank_eq.trans
        (chain_value_dimension H m U)).trans
        (chain_head_dimension_sum ht hh U)
    _ ≤ finrank ℂ V * finrank ℂ (ker U) :=
      chain_column_pair_bound ht U

theorem chain_intertwiner_to_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T : Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] :
    finrank ℂ (ker (Neutral.difference T (0 : Module.End ℂ W))) = finrank ℂ (ker T) * finrank ℂ
      W := by
  choose H hh using fun i => Jordan.exists_head T i
  exact ((((chainHomEquiv hh ht (0 : Module.End ℂ W)).finrank_eq.trans
    (chain_value_dimension H m (0 : Module.End ℂ W))).trans
    (chain_head_dimension_sum ht hh (0 : Module.End ℂ W))).trans
    (chain_column_pair_zero_target (W := W) ht))

theorem chain_centralizer_square {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) :
    finrank ℂ (ker (Neutral.difference T T)) = (∑ i ∈ Finset.range m, column T i ^ 2) := by
  choose H hh using fun i => Jordan.exists_head T i
  simpa only [pow_two] using
    ((chainHomEquiv hh ht T).finrank_eq.trans
      ((chain_value_dimension H m T).trans
        (chain_head_dimension_sum ht hh T)))

theorem chain_intertwiner_transpose {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {T : Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {U : Module.End ℂ W} (hu : U ^ m = 0) :
    finrank ℂ (ker (Neutral.difference T U)) = finrank ℂ (ker (Neutral.difference U T)) := by
  choose H hh using fun i : ℕ => Jordan.exists_head T i
  choose K hk using fun i : ℕ => Jordan.exists_head U i
  have hT : finrank ℂ (ker (Neutral.difference T U)) =
      ∑ i ∈ Finset.range m, column T i * column U i :=
    ((chainHomEquiv hh ht U).finrank_eq.trans (chain_value_dimension H m U)).trans
      (chain_head_dimension_sum ht hh U)
  have hU : finrank ℂ (ker (Neutral.difference U T)) =
      ∑ i ∈ Finset.range m, column U i * column T i :=
    ((chainHomEquiv hk hu T).finrank_eq.trans (chain_value_dimension K m T)).trans
      (chain_head_dimension_sum hu hk T)
  rw [hT, hU]
  exact Finset.sum_congr rfl (fun i _ => Nat.mul_comm _ _)

theorem chain_intertwiner_ranks {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (U : Module.End ℂ W) :
    finrank ℂ (LinearMap.range (Neutral.difference T U)) + (∑ i ∈ Finset.range m, column T i *
      column U i) = finrank ℂ V * finrank ℂ W := by
  choose H hh using Jordan.exists_head T
  have hker :=
    ((chainHomEquiv hh ht U).finrank_eq.trans (chain_value_dimension H m U)).trans
      (chain_head_dimension_sum ht hh U)
  have hdim := (Neutral.difference T U).finrank_range_add_finrank_ker
  rw [Module.finrank_linearMap] at hdim
  rw [← hker]
  exact hdim

theorem chain_intertwiner_from_regular {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {T : Module.End ℂ V} {m : ℕ} (ht : T ^ m = 0) {W : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (U : Module.End ℂ W) (hk : finrank ℂ
    (ker T) ≤ 1) :
    finrank ℂ (ker (Neutral.difference T U)) = finrank ℂ (ker (U ^ finrank ℂ V)) := by
  classical
  have hn : IsNilpotent T := ⟨m, ht⟩
  have hd : T ^ finrank ℂ V = 0 := chain_vanish_at_dimension hn
  choose H hH using fun i : ℕ => Jordan.exists_head T i
  calc
    finrank ℂ (ker (Neutral.difference T U)) =
        finrank ℂ (ChainValues H (finrank ℂ V) U) :=
      LinearEquiv.finrank_eq
        (chainHomEquiv (H := H) (m := finrank ℂ V) hH hd U)
    _ = ∑ i ∈ Finset.range (finrank ℂ V),
          finrank ℂ (H i) * finrank ℂ (ker (U ^ (i + 1))) :=
      chain_value_dimension H (finrank ℂ V) U
    _ = ∑ i ∈ Finset.range (finrank ℂ V), column T i * column U i :=
      chain_head_dimension_sum (H := H) hd hH U
    _ = ∑ i ∈ Finset.range (finrank ℂ V), column U i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [chain_column_profile hn hk i, if_pos (Finset.mem_range.mp hi), one_mul]
    _ = finrank ℂ (ker (U ^ finrank ℂ V)) :=
      (chain_nullity_sum U (finrank ℂ V)).symm

theorem chain_hom_inverse_head {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ChainValues H m U) (i :
    Fin m) (v : H i.val) :
    ((chainHomEquiv hh ht U).symm g).val v.val = (g i v).val := by
  have h := (chainHomEquiv hh ht U).apply_symm_apply g
  have h₁ := congrFun h i
  have h₂ := DFunLike.congr_fun h₁ v
  exact congrArg Subtype.val h₂

end BMSZ.Counting.Analytic
