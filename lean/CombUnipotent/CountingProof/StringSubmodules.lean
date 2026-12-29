import CombUnipotent.CountingProof.StringIntertwiner

/-! # Irreducible submodules for a neutral triple

Invariance under the raising and lowering operators gives invariance
under the neutral operator by the first bracket. The parity in (6.12)
is the dimension of a simple submodule modulo two.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

structure Stable (A : Triple V) (U : Submodule ℂ V) : Prop where
  raise : ∀ x ∈ U, A.E x ∈ U
  lower : ∀ x ∈ U, A.F x ∈ U

theorem Stable.neutral {A : Triple V} {U : Submodule ℂ V} (h : Stable A U) (x : V)
    (hx : x ∈ U) : A.H x ∈ U := by
  rw [← A.ef]
  exact U.sub_mem (h.raise _ (h.lower x hx)) (h.lower _ (h.raise x hx))

structure Simple (A : Triple V) (U : Submodule ℂ V) : Prop extends Stable A U where
  ne : U ≠ ⊥
  minimal : ∀ S : Submodule ℂ V, S ≤ U → Stable A S → S ≠ ⊥ → S = U

def paritySum (A : Triple V) (p : ℕ) : Submodule ℂ V :=
  ⨆ (U : Submodule ℂ V) (_ : Simple A U) (_ : finrank ℂ U % 2 = p), U

structure Intertwines (A : Triple V) (B : Triple W) (T : V →ₗ[ℂ] W) : Prop where
  raise : ∀ x, B.E (T x) = T (A.E x)
  lower : ∀ x, B.F (T x) = T (A.F x)

variable {A : Triple V} {B : Triple W} {U : Submodule ℂ V} {T : V →ₗ[ℂ] W}

theorem Intertwines.image (h : Intertwines A B T) (hu : Stable A U) :
    Stable B (U.map T) := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hu.raise x hx, (h.raise x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hu.lower x hx, (h.lower x).symm⟩

theorem Intertwines.inverse (h : Intertwines A B T) {S : Submodule ℂ W} (hs : Stable B S) :
    Stable A (S.comap T) := by
  constructor
  · intro x hx
    rw [Submodule.mem_comap, ← h.raise]
    exact hs.raise _ hx
  · intro x hx
    rw [Submodule.mem_comap, ← h.lower]
    exact hs.lower _ hx

theorem Intertwines.simple_range (h : Intertwines A B T) (ht : Function.Injective T)
    (hs : Simple A ⊤) : Simple B (range T) := by
  have zero : range T ≠ ⊥ := by
    obtain ⟨x, -, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs.ne
    exact fun e ↦ hx (ht ((show T x = 0 from (e ▸ (mem_range_self T x) :
      T x ∈ (⊥ : Submodule ℂ W))).trans (map_zero T).symm))
  refine ⟨by simpa using h.image hs.toStable, zero, ?_⟩
  intro S hle hh hn
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨x, rfl⟩ := hle hy
  have hx : S.comap T ≠ ⊥ := by
    intro H
    have hz : x ∈ S.comap T := hy
    rw [H, Submodule.mem_bot] at hz
    exact hy0 (by rw [hz, map_zero])
  have hu := hs.minimal _ le_top (h.inverse hh) hx
  refine le_antisymm hle ?_
  rintro _ ⟨v, rfl⟩
  exact (show v ∈ S.comap T from hu.symm ▸ Submodule.mem_top)

theorem Intertwines.bijective_restriction (h : Intertwines A B T) (hs : Simple A U)
    (hw : Simple B ⊤) {x : V} (hx : x ∈ U) (hne : T x ≠ 0) :
    Function.Bijective (T.domRestrict U) := by
  have hi : U ⊓ ker T = ⊥ := by
    by_contra hn
    have ht : Stable A (U ⊓ ker T) := by
      constructor
      · rintro v ⟨hv, he⟩
        exact ⟨hs.raise v hv, mem_ker.mpr (by rw [← h.raise, mem_ker.mp he, map_zero])⟩
      · rintro v ⟨hv, he⟩
        exact ⟨hs.lower v hv, mem_ker.mpr (by rw [← h.lower, mem_ker.mp he, map_zero])⟩
    have hm := hs.minimal _ inf_le_left ht hn
    exact hne (mem_ker.mp (show x ∈ U ⊓ ker T from hm.symm ▸ hx).2)
  have hr : U.map T = ⊤ := by
    apply hw.minimal _ le_top (h.image hs.toStable)
    intro hz
    have hmem : T x ∈ U.map T := ⟨x, hx, rfl⟩
    rw [hz, Submodule.mem_bot] at hmem
    exact hne hmem
  constructor
  · intro z w he
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hm : z.val - w.val ∈ U ⊓ ker T :=
      ⟨U.sub_mem z.prop w.prop, mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr he)⟩
    rwa [hi, Submodule.mem_bot] at hm
  · intro w
    obtain ⟨z, hz, hzw⟩ := (show w ∈ U.map T from hr.symm ▸ Submodule.mem_top)
    exact ⟨⟨z, hz⟩, hzw⟩

end BMSZ.Counting.Neutral
