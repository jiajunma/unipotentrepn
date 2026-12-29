import CombUnipotent.AC.OrbitPointInjective
import CombUnipotent.AC.OrbitPencil
import CombUnipotent.AC.OrbitScalar
import CombUnipotent.AC.OrbitEigenvalue

/-! # A scalar comparison on a nonzero finite fibre
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (J : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

theorem fibre_scalar [IsAlgClosed k] [SMulCommClass k R N]
    [FiniteDimensional k (M ⧸ pointKernel k J M)]
    [FiniteDimensional k (N ⧸ pointKernel k J N)] [Nontrivial (N ⧸ pointKernel k J N)]
    (hc : ∀ r ∈ J, ∀ s ∈ J, Commute r s) (f g : M →ₗ[R] N)
    (hf : away (vanishes J) f) (hg : away (vanishes J) g) :
    ∃ a : N ≃ₗ[R] N, ¬ vanishes J (ModuleCat.of R (N ⧸ (f - a.toLinearMap.comp g).range)) := by
  let p := LinearEquiv.ofBijective (fibreMap k J f) (fibre_bijective k J hc f hf)
  let q := LinearEquiv.ofBijective (fibreMap k J g) (fibre_bijective k J hc g hg)
  obtain ⟨c, x, hc', hx, e⟩ := same_direction p q
  obtain ⟨a, ha⟩ := scalar_lift (R := R) (Y := N) c hc'
  refine ⟨a, fun hi ↦ singular_pencil p q c x hx e ?_⟩
  have eq : fibreMap k J (f - a.toLinearMap.comp g) = p.toLinearMap - c • q.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := (pointKernel k J M).mkQ_surjective y
    change fibreMap k J _ _ =
      fibreMap k J f ((pointKernel k J M).mkQ z) - c • fibreMap k J g ((pointKernel k J M).mkQ z)
    rw [fibre_apply, fibre_apply, fibre_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ha, map_sub, map_smul]
  rw [← eq]
  exact fibre_onto k J _ hi

end BMSZ.AC.Orbit
