import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Compact differences in stable subspaces and images -/

noncomputable section
namespace BMSZ.AC.Compact
open Module
open scoped Classical

variable {G k U V : Type} [CommRing k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] (a : G → End k U)

/-- Differences formed with vectors in a specified subspace. -/
def inside (W : Submodule k U) : Submodule k U :=
  Submodule.span k {z | ∃ g u, u ∈ W ∧ a g u - u = z}

abbrev delta := inside a ⊤

def Stable (W : Submodule k U) : Prop := ∀ g, ∀ u ∈ W, a g u ∈ W

/-- Only this exactness property will be used in lifting a relation. -/
def Strict : Prop :=
  ∀ W : Submodule k U, Stable a W → ∀ u ∈ W, u ∈ delta a → u ∈ inside a W

theorem diff_mem {W : Submodule k U} (g : G) (u : U) (h : u ∈ W) :
    a g u - u ∈ inside a W :=
  Submodule.subset_span ⟨g,u,h,rfl⟩

theorem difference (g : G) (u : U) : a g u - u ∈ delta a :=
  diff_mem _ _ _ Submodule.mem_top

theorem inside_le {W B : Submodule k U}
    (h : ∀ g, ∀ u ∈ W, a g u - u ∈ B) : inside a W ≤ B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,u,hu,rfl⟩
  exact h g u hu

variable {a} {b : G → End k V}
  {f : U →ₗ[k] V} (he : ∀ g u, f (a g u) = b g (f u))

include he in
theorem range_stable : Stable b f.range := by
  rintro g _ ⟨u,rfl⟩
  exact ⟨_,he g u⟩

include he in
theorem map_delta : (delta a).map f = inside b f.range := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    refine inside_le a fun g u _ ↦ ?_
    rw [Submodule.mem_comap,map_sub,he]
    exact diff_mem _ _ _ ⟨u,rfl⟩
  apply inside_le b
  rintro g _ ⟨u,rfl⟩
  exact ⟨_,difference a g u,by rw [map_sub,he]⟩

include he in
theorem maps_delta {x : U} (hx : x ∈ delta a) : f x ∈ delta b := by
  have ht : delta a ≤ (delta b).comap f := by
    refine inside_le a fun g u _ ↦ ?_
    rw [Submodule.mem_comap,map_sub,he]
    exact difference b g _
  exact ht hx

include he in
theorem Strict.lift (hb : Strict b) {x : U} (hx : f x ∈ delta b) :
    ∃ y ∈ delta a, f y = f x := by
  change f x ∈ (delta a).map f
  rw [map_delta he]
  exact hb _ (range_stable he) _ ⟨x,rfl⟩ hx

include he in
theorem Strict.preimage (hb : Strict b) (hf : Function.Injective f) :
    (delta b).comap f = delta a := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,heq⟩ := hb.lift he (Submodule.mem_comap.mp hx)
    rwa [← hf heq]
  exact fun _ hx ↦ maps_delta he hx

include he in
/-- No common exponent is needed for the kernel on representatives. -/
theorem Strict.clear (hb : Strict b) (P : End k U)
    (hp : ∀ g u, P (a g u) = a g (P u))
    (hk : ∀ z, f z = 0 → ∃ n : ℕ, (P ^ n) z = 0)
    (x : U) (hx : f x ∈ delta b) : ∃ n : ℕ, (P ^ n) x ∈ delta a := by
  obtain ⟨y,hy,heq⟩ := hb.lift he hx
  obtain ⟨n,hn⟩ := hk (x - y) (by rw [map_sub,heq,sub_self])
  rw [map_sub,sub_eq_zero] at hn
  refine ⟨n,?_⟩
  rw [hn]
  clear hn
  induction n with
  | zero => simpa using hy
  | succ n ih => rw [pow_succ',mul_apply_eq_comp]; exact maps_delta hp ih

end BMSZ.AC.Compact
