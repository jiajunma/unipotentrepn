import CombUnipotent.AC.OrbitPointScalar
import CombUnipotent.AC.OrbitElementary

/-! # Agreement of two maps into an elementary object
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (J : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

theorem elementary_comparison [IsAlgClosed k] [SMulCommClass k R N]
    [FiniteDimensional k (M ⧸ pointKernel k J M)]
    [FiniteDimensional k (N ⧸ pointKernel k J N)] [Nontrivial (N ⧸ pointKernel k J N)]
    (hc : ∀ r ∈ J, ∀ s ∈ J, Commute r s)
    (ht : elementary (vanishes J) (ModuleCat.of R N)) (f g : M →ₗ[R] N)
    (hf : away (vanishes J) f) (hg : away (vanishes J) g) :
    ∃ a : N ≃ₗ[R] N, vanishes J (ModuleCat.of R (f - a.toLinearMap.comp g).range) := by
  obtain ⟨a, ha⟩ := fibre_scalar k J hc f g hf hg
  exact ⟨a, (ht.2 _).resolve_right ha⟩

end BMSZ.AC.Orbit
