import CombUnipotent.LeviExtension.KernelRelation

/-! # Kernel of evaluation on the full module of regular covariants -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- The kernel at the identity is the maximal ideal of that orbit point
times the module. This includes the full Levi, its real compact part, and
the intermediate subgroups. No finite-dimensionality of the value space
or prior description of the module fibre is needed. -/
theorem covariant_kernel (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H) (D : H → End ℂ U)
    (hi : ∀ h, Function.Injective (D h)) (x : G → U) :
    x ∈ covariantModule hE hl D ∧ x 1 = 0 ↔
      x ∈ identityIdeal (orbitAlgebra s (grading hE)) • covariantModule hE hl D := by
  constructor
  · rintro ⟨hx, h₁⟩
    obtain ⟨ι, T, t, p, hp, hy, he⟩ := kernel_relation hE hs hl hc D hi hx h₁
    exact he.symm ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem_smul (hp i) (hy i)
  · intro hx
    exact ⟨Submodule.smul_le_right hx, identity_ideal_vanishes _ _ hx⟩

end BMSZ.Theory.LeviExtension.CompactBase
