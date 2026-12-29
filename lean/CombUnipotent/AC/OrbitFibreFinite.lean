import CombUnipotent.AC.OrbitPointAction
import CombUnipotent.AC.OrbitPointFinite
import CombUnipotent.AC.OrbitPointNormalized

/-! # Finite-dimensional fibres of modules finite over the coordinate ring
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R) (x : B →ₐ[k] k)
variable {M : Type} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

theorem finite_at (h : finiteOver ι (ModuleCat.of R M)) :
    Module.Finite k (M ⧸ pointKernel k (denominators ι x) M) := by
  let := Module.compHom M ι.toRingHom
  let : Module.Finite B M := h
  let f := (pointKernel k (denominators ι x) M).mkQ
  refine point_finite x f.toAddMonoidHom (Submodule.mkQ_surjective _) ?_
  apply point_normalized
  · intro r hr m
    change f (ι r • m) = f m
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (point_relation k _ _ (show ι r ∈ denominators ι x from ⟨r,hr,rfl⟩) m)
  · intro a m
    change f (ι (algebraMap k B a) • m) = a • f m
    rw [ι.commutes, IsScalarTower.algebraMap_smul, map_smul]

end BMSZ.AC.Orbit
