import CombUnipotent.AC.OrbitPointLifting

/-! # Isomorphisms off the closed complement induce fibre isomorphisms
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (J : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

theorem fibre_injective (hc : ∀ r ∈ J, ∀ s ∈ J, Commute r s) (f : M →ₗ[R] N)
    (h : away (vanishes J) f) : Function.Injective (fibreMap k J f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨x, rfl⟩ := (pointKernel k J M).mkQ_surjective z
  rw [fibre_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  intro hx
  obtain ⟨r, hr, w, hw, ew⟩ := lift_relation k J hc f h.2 (f x) hx
  have hker : r • x - w ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, map_smul, ew, sub_self]
  obtain ⟨s, hs, he⟩ := h.1 ⟨r • x - w, hker⟩
  have he' : s • (r • x - w) = 0 := congrArg Subtype.val he
  have hm := point_relation k J s hs (r • x - w)
  rw [he', zero_sub, Submodule.neg_mem_iff] at hm
  have hrx := (pointKernel k J M).add_mem hm hw
  rw [sub_add_cancel] at hrx
  have hxx := (pointKernel k J M).sub_mem hrx (point_relation k J r hr x)
  rwa [sub_sub_cancel] at hxx

theorem fibre_bijective (hc : ∀ r ∈ J, ∀ s ∈ J, Commute r s) (f : M →ₗ[R] N)
    (h : away (vanishes J) f) : Function.Bijective (fibreMap k J f) :=
  ⟨fibre_injective k J hc f h, fibre_onto k J f h.2⟩

end BMSZ.AC.Orbit
