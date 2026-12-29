import CombUnipotent.Analytic.ChainSpace

/-! # Head maps and the reversed string coordinates -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_row_slot {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) {n : ℕ} (i : Fin (n + 1)) (v : V) :
    chainRow U g n (slot i v) = (U ^ i.rev.val) (g v) := by
  unfold chainRow
  change LinearMap.lsum ℂ (fun _ : Fin (n + 1) ↦ V) ℂ
    (fun j ↦ (U ^ j.rev.val).comp g) (Pi.single i v) = _
  apply LinearMap.lsum_piSingle ℂ (fun _ : Fin (n + 1) ↦ V) ℂ

theorem chain_row_head {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) {n : ℕ} (v : V) :
    chainRow U g n (slot (Fin.last n) v) = g v := by
  change chainRow U g n (Pi.single (Fin.last n) v) = g v
  rw [chainRow, LinearMap.lsum_piSingle]
  simp [Fin.rev_last]

theorem chain_row_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] (U : Module.End ℂ W) (g : V →ₗ[ℂ] W) {n : ℕ} (x : Fin (n + 1) → V) :
    chainRow U g n x = ∑ i : Fin (n + 1), (U ^ i.rev.val) (g (x i)) := by
  classical
  simp [chainRow, LinearMap.lsum_apply]

theorem chain_extension_row {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m :
    ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ∀ i : Fin m, H i.val
    →ₗ[ℂ] W) (i : Fin m) (x : Fin (i.val+1) → H i.val) :
    chainExtension H m U g (chainInclude H m i x) = chainRow U (g i) i.val x := by
  unfold chainExtension chainInclude
  rw [LinearMap.single_apply, LinearMap.lsum_piSingle]

theorem chain_extension_head {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ∀ i : Fin m, H i.val
    →ₗ[ℂ] W) (i : Fin m) (x : H i.val) :
    chainExtension H m U g (chainInclude H m i (slot (Fin.last i.val) x)) = g i x := by
  change (LinearMap.lsum ℂ (fun j : Fin m ↦ Fin (j.val + 1) → H j.val) ℂ
      (fun j ↦ chainRow U (g j) j.val))
    (Pi.single i (slot (Fin.last i.val) x)) = g i x
  rw [LinearMap.lsum_piSingle]
  change (LinearMap.lsum ℂ (fun _ : Fin (i.val + 1) ↦ H i.val) ℂ
      (fun k ↦ (U ^ k.rev.val).comp (g i)))
    (Pi.single (Fin.last i.val) x) = g i x
  rw [LinearMap.lsum_piSingle]
  simp [Fin.rev_last]

theorem chain_extension_sum {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m :
    ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Module.End ℂ W) (g : ∀ i : Fin m, H i.val
    →ₗ[ℂ] W) (x : ChainSpace H m) :
    chainExtension H m U g x = ∑ i : Fin m, chainRow U (g i) i.val (x i) := by
  simp [chainExtension, LinearMap.lsum_apply]

theorem chain_synthesis_power {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} (T : Module.End ℂ V) (i : Fin m) (j : Fin (i.val + 1)) (x : H i.val) :
    chainSynthesis H m T (chainInclude H m i (slot j x)) = (T ^ j.rev.val) x.val := by
  change chainExtension H m T (fun i ↦ (H i.val).subtype)
    (Pi.single i (Pi.single j x)) = (T ^ j.rev.val) x.val
  rw [chainExtension, LinearMap.lsum_piSingle, chainRow,
    LinearMap.lsum_piSingle] <;> rfl

theorem chain_synthesis_natural {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V}
    {m : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ V) (U : Module.End ℂ W) (A
    : V →ₗ[ℂ] W) (ha : ∀ v, U (A v) = A (T v)) (x : ChainSpace H m) :
    A (chainSynthesis H m T x) = chainExtension H m U (fun i ↦ A.comp (H i.val).subtype) x := by
  simp only [chainSynthesis, chainExtension, chainRow, LinearMap.lsum_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (HalfFlag.intertwine_pow (f := A) ha j.rev.val ((H i.val).subtype (x i j))).symm

theorem chain_synthesis_head {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m
    : ℕ} (T : Module.End ℂ V) (i : Fin m) (x : H i.val) :
    chainSynthesis H m T (chainInclude H m i (slot (Fin.last i.val) x)) = x.val := by
  change chainExtension H m T (fun j ↦ (H j.val).subtype)
    (Pi.single i (Pi.single (Fin.last i.val) x)) = x.val
  rw [chainExtension, LinearMap.lsum_piSingle, chainRow, LinearMap.lsum_piSingle]
  simp [Fin.rev_last]

end BMSZ.Counting.Analytic
