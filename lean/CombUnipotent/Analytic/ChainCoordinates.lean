import CombUnipotent.Analytic.ChainRowAction
import CombUnipotent.Analytic.ChainEntries
import CombUnipotent.Analytic.ChainRelations

/-! # Transport and detection of the generating ends -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_extension_injective {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ
    V} {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) :
    Function.Injective (chainExtension H m U) := by
  intro g₁ g₂ h
  funext i
  apply LinearMap.ext
  intro v
  have h' := DFunLike.congr_fun h (chainInclude H m i (slot (Fin.last i.val) v))
  rw [chain_extension_head, chain_extension_head] at h'
  exact h'

theorem chain_extension_image {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ∀ i : Fin m, H i.val
    →ₗ[ℂ] W) (i : Fin m) :
    LinearMap.range (g i) ≤ LinearMap.range (chainExtension H m U g) := by
  intro y hy
  rcases hy with ⟨v, rfl⟩
  exact ⟨chainInclude H m i (slot (Fin.last i.val) v), chain_extension_head U g i v⟩

theorem chain_extension_annihilator {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ
    V} {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ∀ i : Fin m, H
    i.val →ₗ[ℂ] W) {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (B : W →ₗ[ℂ] Z) :
    B.comp (chainExtension H m U g) = 0 ↔ ∀ (i : Fin m) (j : Fin (i.val+1)) (x : H i.val), B ((U
      ^ j.rev.val) (g i x)) = 0 := by
  constructor
  · intro h i j x
    have h' := congrArg
      (fun f : ChainSpace H m →ₗ[ℂ] Z => f (chainInclude H m i (slot j x))) h
    change B (chainExtension H m U g (chainInclude H m i (slot j x))) = 0 at h'
    rw [chain_extension_row, chain_row_slot] at h'
    exact h'
  · intro h
    apply LinearMap.ext
    intro y
    change B (chainExtension H m U g y) = 0
    rw [chain_extension_sum, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [chain_row_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    exact h i j (y i j)

theorem chain_synthesis_contains {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V}
    {m : ℕ} (T : Module.End ℂ V) (i : ℕ) (hi : i < m) :
    H i ≤ LinearMap.range (chainSynthesis H m T) := by
  intro v hv
  refine ⟨chainInclude H m (⟨i, hi⟩ : Fin m)
    (slot (Fin.last i) (⟨v, hv⟩ : H i)), ?_⟩
  exact chain_synthesis_head T (⟨i, hi⟩ : Fin m) (⟨v, hv⟩ : H i)

theorem chain_synthesis_row_bound {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ
    V} {m : ℕ} (T : Module.End ℂ V) (P : Submodule ℂ V) (hp : ∀ x ∈ P, T x ∈ P) (hb : ∀ i < m, H i
    ≤ P) :
    LinearMap.range (chainSynthesis H m T) ≤ P := by
  have hpow : ∀ k : ℕ, ∀ y ∈ P, (T ^ k) y ∈ P := by
    intro k
    induction k with
    | zero =>
        intro y hy
        simpa using hy
    | succ k ih =>
        intro y hy
        rw [pow_succ', Module.End.mul_apply]
        exact hp _ (ih y hy)
  rintro y ⟨x, rfl⟩
  have hsynth :
      chainSynthesis H m T x =
        chainExtension H m T (fun i ↦ (H i.val).subtype) x := by
    have h := chain_synthesis_natural (H := H) (m := m) T T
      (LinearMap.id : V →ₗ[ℂ] V) (by intro v; rfl) x
    simpa using h
  rw [hsynth, chain_extension_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [chain_row_sum]
  apply Submodule.sum_mem
  intro j hj
  apply hpow j.rev.val
  exact hb i.val i.isLt (x i j).property

theorem chain_weight_on_slot {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} (i : Fin m) (j : Fin (i.val+1)) (x : H i.val) :
    chainWeight H m (chainInclude H m i (slot j x)) = (twice j : ℂ) • chainInclude H m i (slot j
      x) := by rw [chain_weight_include, StringSpace.neutral_slot, map_smul]

theorem chain_shift_at_start {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} (i : Fin m) (x : H i.val) :
    chainShift H m (chainInclude H m i (slot 0 x)) = 0 := by
  rw [chain_shift_include, StringSpace.first, map_zero]

theorem chain_shift_at_successor {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V}
    {m : ℕ} (i : Fin m) (j : Fin i.val) (x : H i.val) :
    chainShift H m (chainInclude H m i (slot j.succ x)) = chainInclude H m i (slot j.castSucc x)
      := by rw [chain_shift_include, StringSpace.lower j x]

theorem chain_shift_transport {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (x : ChainSpace H m) :
    T (chainSynthesis H m T x) = chainSynthesis H m T (chainShift H m x) := by
  unfold chainSynthesis
  rw [chain_extension_sum, chain_extension_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact chain_row_intertwines T (H i.val).subtype
    (fun v ↦ mem_ker.mp ((hh i.val).le v.property)) (x i)

end BMSZ.Counting.Analytic
