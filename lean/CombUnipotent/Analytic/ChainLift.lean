import CombUnipotent.Analytic.ChainEvaluation

/-! # Lifting prescribed values and recovering intertwiners -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_lift_head {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m : ℕ}
    {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ChainValues H m U) (i :
    Fin m) (v : H i.val) :
    chainLift H m U g (chainInclude H m i (slot (Fin.last i.val) v)) = (g i v).val := by
  unfold chainLift
  rw [chain_extension_head]
  rfl

theorem chain_lift_intertwines {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V}
    {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ChainValues H m U)
    (x : ChainSpace H m) :
    U (chainLift H m U g x) = chainLift H m U g (chainShift H m x) := by
  rw [chainLift, chain_extension_sum, chain_extension_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact chain_row_intertwines U ((ker (U ^ (i.val + 1))).subtype.comp (g i)) (n := i.val)
    (fun v ↦ mem_ker.mp (g i v).property) (x i)

theorem chain_lift_injective {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) :
    Function.Injective (chainLift H m U) := by
  intro f g h
  funext i
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have he := congrArg (fun L : ChainSpace H m →ₗ[ℂ] W =>
    L (chainInclude H m i (slot (Fin.last i.val) v))) h
  change chainExtension H m U (fun j ↦ (ker (U ^ (j.val + 1))).subtype.comp (f j))
      (chainInclude H m i (slot (Fin.last i.val) v)) =
    chainExtension H m U (fun j ↦ (ker (U ^ (j.val + 1))).subtype.comp (g j))
      (chainInclude H m i (slot (Fin.last i.val) v)) at he
  rw [chain_extension_head, chain_extension_head] at he
  exact he

theorem chain_evaluation_injective {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ
    V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) {W : Type*} [AddCommGroup W]
    [Module ℂ W] (U : Module.End ℂ W) (ht : T ^ m = 0) :
    Function.Injective (chainEvaluation hh m U) := by
  intro A B h
  apply Subtype.ext
  apply chain_map_ext hh ht A.property B.property
  intro i x
  have hi := congrFun h i
  have hx := DFunLike.congr_fun hi x
  exact congrArg Subtype.val hx

theorem chain_lift_after_evaluation {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ
    V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) {W : Type*} [AddCommGroup W]
    [Module ℂ W] (U : Module.End ℂ W) (A : ker (Neutral.difference T U)) (x : ChainSpace H m) :
    chainLift H m U (chainEvaluation hh m U A) x = A.val (chainSynthesis H m T x) := by
  exact (chain_synthesis_natural (H := H) T U A.val
    ((Neutral.difference_zero T U A.val).mp (mem_ker.mp A.property)) x).symm

theorem chain_preimage_lifts {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (U : Module.End ℂ W) (B : V →ₗ[ℂ] W) (hB : B ∈ ker (Neutral.difference T U)) (g : ChainValues
    H m U) (he : B.comp (chainSynthesis H m T) = chainLift H m U g) :
    chainEvaluation hh m U ⟨B, hB⟩ = g := by
  funext i
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change B v.val = (g i v).val
  have h := congrArg (fun f : ChainSpace H m →ₗ[ℂ] W => f
    (chainInclude H m i (slot (Fin.last i.val) v))) he
  simpa [chainLift, chain_synthesis_head, chain_extension_head] using h

theorem chain_extension_intertwiner_criterion {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ →
    Submodule ℂ V} {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ∀ i
    : Fin m, H i.val →ₗ[ℂ] W) :
    (∀ x, U (chainExtension H m U g x) = chainExtension H m U g (chainShift H m x)) ↔ ∀ i : Fin
      m, LinearMap.range (g i) ≤ ker (U ^ (i.val+1)) := by
  constructor
  · intro h i
    refine chain_row_forces_kernel U (g i) (n := i.val) ?_
    intro x
    simpa only [chain_extension_row, chain_shift_include] using
      h (chainInclude H m i x)
  · intro h x
    rw [chain_extension_sum U g x, map_sum,
      chain_extension_sum U g (chainShift H m x)]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact chain_row_intertwines U (g i) (n := i.val)
      (fun v ↦ mem_ker.mp (h i ⟨v, rfl⟩)) (x i)

theorem chain_lift_slot {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m : ℕ}
    {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ChainValues H m U) (i :
    Fin m) (j : Fin (i.val+1)) (v : H i.val) :
    chainLift H m U g (chainInclude H m i (slot j v)) = (U ^ j.rev.val) (g i v).val := by
  unfold chainLift
  rw [chain_extension_row, chain_row_slot] <;> rfl

end BMSZ.Counting.Analytic
