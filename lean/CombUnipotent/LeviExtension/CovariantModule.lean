import CombUnipotent.LeviExtension.WittBase
import CombUnipotent.LeviExtension.EffectiveAmbient

/-! # The module of right covariants over the split orbit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Regular functions satisfying the specified right transformation law.
The compact subgroup may be the full Levi or its real compact part. -/
def covariantModule (hl : H ≤ levi s E) (D : H → End ℂ U) :
    Submodule (orbitAlgebra s (grading hE)) (G → U) where
  carrier := {x | x ∈ regular (CoverRing.ring s) U ∧
    ∀ g (h : H), x (g * h.val) = D h (x g)}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ h ↦ (map_zero (D h)).symm⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨Submodule.add_mem _ hx.1 hy.1, fun g h ↦ ?_⟩
    simp only [Pi.add_apply, hx.2, hy.2, map_add]
  smul_mem' := by
    intro c x hx
    refine ⟨(regular (CoverRing.ring s) U).smul_mem
      ⟨_, matrix_regular (orbit_regular _ _ c.prop)⟩ hx.1, fun g h ↦ ?_⟩
    change c.val (g * h.val) • x (g * h.val) = D h (c.val g • x g)
    have hh := (fixes_iff_levi hE s h.val).mpr (hl h.prop)
    rw [hx.2, map_smul, orbit_invariant _ _ c.prop g h.val hh]

end BMSZ.Theory.LeviExtension.CompactBase
