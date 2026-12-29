import CombUnipotent.Analytic.ChainCoordinates

/-! # The Jordan synthesis map and its invariant subspaces -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan BMSZ.Orbit.StringSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem chain_synthesis_bijective {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ
    V] {H : ℕ → Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m
    = 0) :
    Function.Bijective (chainSynthesis H m T) := by
  have hs : Function.Surjective (chainSynthesis H m T) := by
    apply LinearMap.range_eq_top.mp
    apply Jordan.spans hh ht
    · rintro x ⟨y, rfl⟩
      exact ⟨chainShift H m y, (chain_shift_transport hh y).symm⟩
    · intro i hi
      exact chain_synthesis_contains T i hi
  exact ⟨(chain_synthesis_injective_iff hh ht).mpr hs, hs⟩

theorem chain_synthesis_commutes_power {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ →
    Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (k : ℕ) (x : ChainSpace
    H m) :
    (T ^ k) (chainSynthesis H m T x) = chainSynthesis H m T ((chainShift H m ^ k) x) := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      calc
        (T ^ (k + 1)) (chainSynthesis H m T x) =
            T ((T ^ k) (chainSynthesis H m T x)) := by
              rw [pow_succ', Module.End.mul_apply]
        _ = T (chainSynthesis H m T ((chainShift H m ^ k) x)) := by
              rw [ih]
        _ = chainSynthesis H m T (chainShift H m ((chainShift H m ^ k) x)) :=
              chain_shift_transport hh _
        _ = chainSynthesis H m T ((chainShift H m ^ (k + 1)) x) := by
              rw [pow_succ', Module.End.mul_apply]

theorem chain_synthesis_preimage_invariant {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ →
    Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (P : Submodule ℂ V) (hp
    : ∀ x ∈ P, T x ∈ P) (x : ChainSpace H m) (hx : x ∈ P.comap (chainSynthesis H m T)) :
    chainShift H m x ∈ P.comap (chainSynthesis H m T) := by
  rw [Submodule.mem_comap]
  rw [← chain_shift_transport hh]
  exact hp _ hx

theorem chain_synthesis_image_invariant {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ →
    Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (Q : Submodule ℂ
    (ChainSpace H m)) (hq : ∀ x ∈ Q, chainShift H m x ∈ Q) (v : V) (hv : v ∈ Q.map (chainSynthesis
    H m T)) :
    T v ∈ Q.map (chainSynthesis H m T) := by
  rcases hv with ⟨x, hx, rfl⟩
  exact ⟨chainShift H m x, hq _ hx, (chain_shift_transport hh x).symm⟩

theorem chain_synthesis_invariant_hull {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ →
    Submodule ℂ V} {m : ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (P : Submodule ℂ V) (hp
    : ∀ x ∈ P, T x ∈ P) :
    LinearMap.range (chainSynthesis H m T) ≤ P ↔ ∀ i < m, H i ≤ P := by
  constructor
  · intro h i hi
    exact (chain_synthesis_contains (H := H) (m := m) T i hi).trans h
  · intro h
    exact chain_synthesis_row_bound T P hp h

theorem chain_head_disjoint_range {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ
    V} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (i : ℕ) :
    Disjoint (LinearMap.range T) (H i) := by
  rw [Submodule.disjoint_def]
  intro x hx hxH
  have hxlower : x ∈ Jordan.lower T i := by
    rw [Jordan.lower_eq]
    refine ⟨(hh i).le hxH, ?_⟩
    exact (le_sup_right : LinearMap.range T ≤ LinearMap.ker (T ^ i) ⊔ LinearMap.range T) hx
  exact (Submodule.disjoint_def.mp (hh i).disjoint x hxlower hxH)

theorem chain_head_vanish {V : Type*} [AddCommGroup V] [Module ℂ V] {H : ℕ → Submodule ℂ V} {m :
    ℕ} {T : Module.End ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T ^ m = 0) (i : ℕ) (hi : m ≤ i) :
    H i = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  apply (Submodule.disjoint_def.mp (hh i).disjoint)
  · exact Jordan.lower_small T i (by
      rw [LinearMap.mem_ker, pow_eq_zero_of_le hi ht]
      simp)
  · exact hv

end BMSZ.Counting.Analytic
