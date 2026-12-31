import CombUnipotent.LeviExtension.WittMiddle

/-! # The parametrized vectors satisfy the adapted symmetry -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V}

/-- The parametrized vectors satisfy the adapted symmetry. -/
theorem pencil_orbit_positive (hl : l ∈ Q.complexK) (hs : ∀ a b w, Q.S (F ((a, b), w)) = F ((D b, D a), R w)) (r : W ≃ₗ[ℂ] ↥(middle Q E)) (fr : ∀ w : W, (r w : V) = l (F ((0, 0), w))) : ∀ w : W, hE.adapted.space.S (r w) = r (R w) := by
  intro w
  apply Subtype.ext
  change Q.S (r w : V) = (r (R w) : V)
  calc
    Q.S (r w : V) = Q.S (l (F ((0, 0), w))) :=
      congrArg (fun x => Q.S x) (fr w)
    _ = l (Q.S (F ((0, 0), w))) := (Q.mem_complexK.mp hl).2 _
    _ = l (F ((D 0, D 0), R w)) :=
      congrArg (fun x => l x) (hs 0 0 w)
    _ = l (F ((0, 0), R w)) := by simp only [map_zero]
    _ = (r (R w) : V) := (fr (R w)).symm

end BMSZ.Theory.LeviExtension.Effective
