import CombUnipotent.AC.OrbitVanishing
import Mathlib.Algebra.Algebra.Tower

/-! # The fibre at a point using normalized denominators
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable (k : Type) [Field k] {R : Type} [Ring R] [Algebra k R] (J : Submonoid R)
    {M N : Type} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [AddCommGroup N] [Module R N] [Module k N] [IsScalarTower k R N]

/-- Take for $J$ the multiplicative monoid of functions with value one.
The resulting relations generate the action of the maximal ideal. -/
def pointKernel (M : Type) [AddCommGroup M] [Module R M] [Module k M] :
    Submodule k M :=
  Submodule.span k {x | ∃ r ∈ J, ∃ y : M, x = r • y - y}

theorem point_relation (r : R) (hr : r ∈ J) (x : M) :
    r • x - x ∈ pointKernel k J M :=
  Submodule.subset_span ⟨r, hr, x, rfl⟩

theorem point_stable (r : R) (hr : r ∈ J) {x : M} (hx : x ∈ pointKernel k J M) :
    r • x ∈ pointKernel k J M := by
  have e := (pointKernel k J M).add_mem (point_relation k J r hr x) hx
  rwa [sub_add_cancel] at e

theorem point_map (f : M →ₗ[R] N) :
    pointKernel k J M ≤ (pointKernel k J N).comap (f.restrictScalars k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r, hr, x, rfl⟩
  change f (r • x - x) ∈ pointKernel k J N
  rw [map_sub, map_smul]
  exact point_relation k J r hr _

/-- Linear map induced on fibres, without any freeness assumption. -/
def fibreMap (f : M →ₗ[R] N) : (M ⧸ pointKernel k J M) →ₗ[k] (N ⧸ pointKernel k J N) :=
  (pointKernel k J M).mapQ (pointKernel k J N) (f.restrictScalars k) (point_map k J f)

theorem fibre_apply (f : M →ₗ[R] N) (x : M) :
    fibreMap k J f ((pointKernel k J M).mkQ x) = (pointKernel k J N).mkQ (f x) := rfl

end BMSZ.AC.Orbit
