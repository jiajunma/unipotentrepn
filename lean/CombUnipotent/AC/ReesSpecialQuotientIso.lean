import CombUnipotent.AC.ReesKernel

/-! # Specializing a surjection to the quotient fibre
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : End A M) (g : End A N) (i : M →ₗ[A] N) (h : ∀ x, i (f x) = g (i x))

include h in
theorem special_surj_iso (hp : Function.Surjective i) :
  Nonempty ((M ⧸ (f.range ⊔ i.ker)) ≃ₗ[A] (N ⧸ g.range)) := by
  let q : M →ₗ[A] N ⧸ g.range := g.range.mkQ.comp i
  have hq : Function.Surjective q := by
    intro n
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective g.range n
    obtain ⟨x, hx⟩ := hp y
    refine ⟨x, ?_⟩
    change g.range.mkQ (i x) = n
    rw [hx, hy]
  have hk : q.ker = f.range ⊔ i.ker := by
    apply le_antisymm
    · intro x hx
      have hix : i x ∈ g.range := by
        exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hx)
      rcases hix with ⟨y, hy⟩
      obtain ⟨z, hz⟩ := hp y
      have hxsub : x - f z ∈ i.ker := by
        apply LinearMap.mem_ker.mpr
        rw [map_sub, h z, hz, hy, sub_self]
      have h1 : f z ∈ f.range ⊔ i.ker :=
        (show f.range ≤ f.range ⊔ i.ker from le_sup_left) ⟨z, rfl⟩
      have h2 : x - f z ∈ f.range ⊔ i.ker :=
        (show i.ker ≤ f.range ⊔ i.ker from le_sup_right) hxsub
      have hsum := add_mem h1 h2
      have heq : f z + (x - f z) = x := by abel
      rw [heq] at hsum
      exact hsum
    · apply sup_le
      · rintro _ ⟨z, rfl⟩
        apply LinearMap.mem_ker.mpr
        change g.range.mkQ (i (f z)) = 0
        rw [h z]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨i z,rfl⟩
      · intro x hx
        apply LinearMap.mem_ker.mpr
        change g.range.mkQ (i x) = 0
        have hix : i x = 0 := LinearMap.mem_ker.mp hx
        rw [hix, map_zero]
  rw [← hk]
  exact ⟨q.quotKerEquivOfSurjective hq⟩

end BMSZ.AC.Rees
