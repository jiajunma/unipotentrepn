import CombUnipotent.Analytic.ChainSpace
import CombUnipotent.CountingProof.NeutralOperators

/-! # Intertwiners on the kernel filtration and the chosen heads -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting

theorem chain_map_kernels {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {T : Module.End ℂ V} {U : Module.End ℂ W} (A : V →ₗ[ℂ] W) (ha : A ∈ ker
    (Neutral.difference T U)) (i : ℕ) :
    ker (T^i) ≤ (ker (U^i)).comap A := by
  have hcomm : ∀ x, U (A x) = A (T x) :=
    (Neutral.difference_zero T U A).mp (LinearMap.mem_ker.mp ha)
  intro x hx
  change A x ∈ ker (U ^ i)
  apply LinearMap.mem_ker.mpr
  have hx' : (T ^ i) x = 0 := LinearMap.mem_ker.mp hx
  have hpow := HalfFlag.intertwine_pow (f := A) hcomm i x
  rw [hx', map_zero] at hpow
  exact hpow

theorem chain_map_images {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {T : Module.End ℂ V} {U : Module.End ℂ W} (A : V →ₗ[ℂ] W) (ha : A ∈ ker
    (Neutral.difference T U)) (i : ℕ) :
    (LinearMap.range (T^i)).map A ≤ LinearMap.range (U^i) := by
  have hcomm : ∀ x, U (A x) = A (T x) :=
    (Neutral.difference_zero T U A).mp (mem_ker.mp ha)
  rintro y ⟨x, ⟨z, rfl⟩, rfl⟩
  exact ⟨A z, HalfFlag.intertwine_pow (f := A) hcomm i z⟩

theorem chain_map_level {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {T : Module.End ℂ V} {U : Module.End ℂ W} (A : V →ₗ[ℂ] W) (ha : A ∈ ker
    (Neutral.difference T U)) (i : ℕ) :
    (ker T ⊓ LinearMap.range (T^i) : Submodule ℂ V).map A ≤ ker U ⊓ LinearMap.range (U^i) := by
  have hcomm : ∀ x, U (A x) = A (T x) :=
    (Neutral.difference_zero T U A).mp (LinearMap.mem_ker.mp ha)
  intro z hz
  rcases Submodule.mem_map.mp hz with ⟨x, hx, rfl⟩
  have hxT : T x = 0 := LinearMap.mem_ker.mp hx.1
  refine ⟨LinearMap.mem_ker.mpr ?_, ?_⟩
  · rw [hcomm x, hxT, map_zero]
  · rcases hx.2 with ⟨y, hy⟩
    refine ⟨A y, ?_⟩
    rw [HalfFlag.intertwine_pow (f := A) hcomm i y, hy]

theorem chain_map_head {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {T :
    Module.End ℂ V} (hh : ∀ i, Head T i (H i)) {W : Type*} [AddCommGroup W] [Module ℂ W] {U :
    Module.End ℂ W} (A : V →ₗ[ℂ] W) (ha : A ∈ ker (Neutral.difference T U)) (i : ℕ) (x : H i) :
    A x ∈ ker (U^(i+1)) := by
  have ha' : ∀ y, U (A y) = A (T y) :=
    (Neutral.difference_zero T U A).mp (mem_ker.mp ha)
  apply mem_ker.mpr
  rw [HalfFlag.intertwine_pow (f := A) ha' (i + 1) x]
  have hx : (T ^ (i + 1)) (x : V) = 0 :=
    mem_ker.mp ((Jordan.Head.le (hh i)) x.property)
  rw [hx, map_zero]

theorem chain_map_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m : ℕ}
    {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) {W : Type*} [AddCommGroup W] [Module ℂ W] {U :
    Module.End ℂ W} (ht : T ^ m = 0) (A : V →ₗ[ℂ] W) (ha : A ∈ ker (Neutral.difference T U)) (hz :
    ∀ i : Fin m, ∀ x : H i.val, A x = 0) :
    A = 0 := by
  have hdiff : Neutral.difference T U A = 0 := by
    simpa using ha
  have hcomm : ∀ x, U (A x) = A (T x) :=
    (Neutral.difference_zero T U A).mp hdiff
  apply ker_eq_top.mp
  apply Jordan.spans hh ht (P := ker A)
  · intro x hx
    change A x = 0 at hx
    change A (T x) = 0
    rw [← hcomm x, hx, map_zero]
  · intro i hi x hx
    change A x = 0
    exact hz ⟨i, hi⟩ ⟨x, hx⟩

theorem chain_map_ext {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m : ℕ} {T
    : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) {W : Type*} [AddCommGroup W] [Module ℂ W] {U :
    Module.End ℂ W} (ht : T ^ m = 0) {A B : V →ₗ[ℂ] W} (ha : A ∈ ker (Neutral.difference T U)) (hb
    : B ∈ ker (Neutral.difference T U)) (he : ∀ i : Fin m, ∀ x : H i.val, A x = B x) :
    A = B := by
  apply sub_eq_zero.mp
  apply ker_eq_top.mp
  refine Jordan.spans hh ht ?_ ?_
  · intro x hx
    apply LinearMap.mem_ker.mpr
    have hx0 : (A - B) x = 0 := LinearMap.mem_ker.mp hx
    have hab : A - B ∈ ker (Neutral.difference T U) := sub_mem ha hb
    have hdiff : Neutral.difference T U (A - B) = 0 :=
      LinearMap.mem_ker.mp hab
    have hcomm := (Neutral.difference_zero T U (A - B)).mp hdiff
    calc
      (A - B) (T x) = U ((A - B) x) := (hcomm x).symm
      _ = 0 := by rw [hx0, map_zero]
  · intro i hi x hx
    apply LinearMap.mem_ker.mpr
    have hAB : A x = B x := he ⟨i, hi⟩ ⟨x, hx⟩
    change A x - B x = 0
    exact sub_eq_zero.mpr hAB

theorem chain_map_head_injective {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V}
    {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) {W : Type*} [AddCommGroup W] [Module ℂ W] {U :
    Module.End ℂ W} (A : V →ₗ[ℂ] W) (ha : A ∈ ker (Neutral.difference T U)) (hi :
    Function.Injective A) (i : ℕ) (x : H i) (hx : A x ∈ ker (U ^ i)) :
    x = 0 := by
  have hcomm : ∀ y, U (A y) = A (T y) :=
    (Neutral.difference_zero T U A).mp (LinearMap.mem_ker.mp ha)
  have hpow : (U ^ i) (A (x : V)) = A ((T ^ i) (x : V)) :=
    HalfFlag.intertwine_pow (f := A) hcomm i (x : V)
  have hA : A ((T ^ i) (x : V)) = 0 := by
    rw [← hpow]
    exact LinearMap.mem_ker.mp hx
  have hTi : (T ^ i) (x : V) = 0 := by
    apply hi
    simpa using hA
  have hlow : (x : V) ∈ Jordan.lower T i := by
    first
    | exact (Jordan.lower_small T i).mpr (by simpa using hTi)
    | exact Jordan.lower_small T i (by simpa using hTi)
    | exact Jordan.lower_small T i (x : V) (by simpa using hTi)
  have hd : Disjoint (H i) (Jordan.lower T i) := by
    first
    | exact (hh i).disjoint
    | exact (hh i).disjoint.symm
  have hz : (x : V) = 0 := by
    apply Submodule.disjoint_def.mp hd
    · exact x.property
    · exact hlow
  exact Subtype.ext hz

theorem chain_map_lower {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {T : Module.End ℂ V} {U : Module.End ℂ W} (A : V →ₗ[ℂ] W) (ha : A ∈ ker
    (Neutral.difference T U)) (i : ℕ) :
    (Jordan.lower T i).map A ≤ Jordan.lower U i := by
  rw [Jordan.lower_eq, Jordan.lower_eq]
  rintro _ ⟨x, ⟨hx, hx2⟩, rfl⟩
  have h := (Neutral.difference_zero T U A).mp (mem_ker.mp ha)
  have hk : ∀ (k : ℕ) (v : V), v ∈ ker (T ^ k) → A v ∈ ker (U ^ k) := by
    intro k v hv
    rw [mem_ker, HalfFlag.intertwine_pow (f := A) h k v, mem_ker.mp hv, map_zero]
  refine ⟨hk _ _ hx, ?_⟩
  obtain ⟨y, hy, w, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx2
  exact Submodule.mem_sup.mpr ⟨A y, hk _ _ hy, U (A z), ⟨A z, rfl⟩, by rw [h z, map_add]⟩

end BMSZ.Counting.Analytic
