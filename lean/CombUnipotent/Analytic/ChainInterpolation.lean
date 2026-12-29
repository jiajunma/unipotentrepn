import CombUnipotent.Analytic.ChainLift
import CombUnipotent.Analytic.ChainEquivalence

/-! # Interpolation from head values and the inverse to evaluation -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_evaluation_surjective {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m
    = 0) {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) :
    Function.Surjective (chainEvaluation hh m U) := by
  intro g
  let e := chainEquiv hh ht
  let B := (chainLift H m U g).comp e.symm.toLinearMap
  have hBe (y : ChainSpace H m) : B (e y) = chainLift H m U g y := by
    simp [B]
  have he : B.comp (chainSynthesis H m T) = chainLift H m U g := by
    apply LinearMap.ext
    intro x
    change B (e x) = chainLift H m U g x
    exact hBe x
  have hB : B ∈ ker (Neutral.difference T U) := by
    rw [LinearMap.mem_ker, Neutral.difference_zero]
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    have ht' : T (e x) = e (chainShift H m x) := chain_shift_transport hh x
    rw [ht', hBe x, hBe (chainShift H m x)]
    exact chain_lift_intertwines U g x
  refine ⟨⟨B, hB⟩, ?_⟩
  exact chain_preimage_lifts hh U B hB g he

theorem chain_evaluation_bijective {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m
    = 0) {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) :
    Function.Bijective (chainEvaluation hh m U) := by
  refine ⟨chain_evaluation_injective hh U ht, ?_⟩
  intro g
  let e := chainEquiv (H := H) (m := m) (T := T) hh ht
  let B := (chainLift H m U g).comp e.symm.toLinearMap
  have hBe (y : ChainSpace H m) :
      B (e y) = chainLift H m U g y := by
    change chainLift H m U g (e.symm (e y)) = chainLift H m U g y
    rw [e.symm_apply_apply]
  have he : B.comp (chainSynthesis H m T) = chainLift H m U g := by
    apply LinearMap.ext
    intro x
    exact hBe x
  have hB : B ∈ ker (Neutral.difference T U) := by
    rw [mem_ker, Neutral.difference_zero]
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    have ht' : T (e x) = e (chainShift H m x) := chain_shift_transport hh x
    rw [ht', hBe x, hBe (chainShift H m x)]
    exact chain_lift_intertwines U g x
  exact ⟨⟨B, hB⟩, chain_preimage_lifts hh U B hB g he⟩

theorem chain_extension_commutes {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (B : V →ₗ[ℂ] W) (g :
    ChainValues H m U) (he : B.comp (chainSynthesis H m T) = chainLift H m U g) :
    B ∈ ker (Neutral.difference T U) := by
  rw [LinearMap.mem_ker, Neutral.difference_zero]
  intro x
  obtain ⟨y, hy⟩ := (chainEquiv hh ht).surjective x
  rw [← hy]
  change U (B (chainSynthesis H m T y)) =
    B (T (chainSynthesis H m T y))
  have h1 := DFunLike.congr_fun he y
  have h2 := DFunLike.congr_fun he (chainShift H m y)
  change B (chainSynthesis H m T y) = chainLift H m U g y at h1
  change B (chainSynthesis H m T (chainShift H m y)) =
    chainLift H m U g (chainShift H m y) at h2
  calc
    U (B (chainSynthesis H m T y)) =
        U (chainLift H m U g y) := by rw [h1]
    _ = chainLift H m U g (chainShift H m y) :=
        chain_lift_intertwines U g y
    _ = B (chainSynthesis H m T (chainShift H m y)) := h2.symm
    _ = B (T (chainSynthesis H m T y)) := by
        rw [← chain_shift_transport hh y]

theorem chain_reconstruct {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H : ℕ
    → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) {W :
    Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (A : ker (Neutral.difference T U)) :
    A.val = (chainLift H m U (chainEvaluation hh m U A)).comp (chainEquiv hh
      ht).symm.toLinearMap := by
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := (chainEquiv hh ht).surjective v
  change A.val (chainSynthesis H m T x) =
    chainLift H m U (chainEvaluation hh m U A)
      ((chainEquiv hh ht).symm (chainEquiv hh ht x))
  rw [LinearEquiv.symm_apply_apply]
  exact (chain_lift_after_evaluation hh U A x).symm

theorem chain_interpolation_head {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m =
    0) {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ChainValues H m U) (i :
    Fin m) (v : H i.val) :
    chainLift H m U g ((chainEquiv hh ht).symm v.val) = (g i v).val := by
  have he : chainEquiv hh ht (chainInclude H m i (slot (Fin.last i.val) v)) = v.val :=
    chain_synthesis_head T i v
  rw [← he, LinearEquiv.symm_apply_apply]
  exact chain_lift_head U g i v

theorem chain_evaluation_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {H
    : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (A : ker (Neutral.difference T
    U)) :
    chainEvaluation hh m U A = 0 ↔ A.val = 0 := by
  constructor
  · intro h
    have hA : A = 0 := by
      apply chain_evaluation_injective hh U ht
      simpa using h
    simpa using congrArg Subtype.val hA
  · intro h
    have hA : A = 0 := by
      apply Subtype.ext
      simpa using h
    rw [hA, map_zero]

theorem chain_evaluation_maps_kernel {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional
    ℂ V] {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^
    m = 0) {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (A : ker
    (Neutral.difference T U)) (g : ChainValues H m U) :
    chainEvaluation hh m U A = g ↔ A.val.comp (chainSynthesis H m T) = chainLift H m U g := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    calc
      (A.val.comp (chainSynthesis H m T)) x = A.val (chainSynthesis H m T x) := rfl
      _ = chainLift H m U (chainEvaluation hh m U A) x :=
        (chain_lift_after_evaluation hh U A x).symm
      _ = chainLift H m U g x := by rw [h]
  · intro h
    exact chain_preimage_lifts hh U A.val A.property g h

end BMSZ.Counting.Analytic
