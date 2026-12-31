import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # The pencil frame intertwines the compact grading with J -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (H : ((↥E × ↥E) × ↥(middle Q E)) ≃ₗ[ℂ] V)

/-- The pencil frame intertwines the compact grading with J. -/
theorem pencil_orbit_source
    (hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0))
    (hg : ∀ (a b : E) (w : middle Q E), CompactBase.grading hE (H ((a, b), w)) = H ((a, -b), 0))
    (g : U ≃ₗ[ℂ] ↥E)
    (l : (U × U) ≃ₗ[ℂ] (↥E × ↥E))
    (r : W ≃ₗ[ℂ] ↥(middle Q E))
    (hl : ∀ a b, l (a, b) = (g a, g (D b))) :
    ∀ v, CompactBase.grading hE ((F.symm.trans ((l.prodCongr r).trans H)) v) =
      (F.symm.trans ((l.prodCongr r).trans H)) (J v) := by
  intro v
  obtain ⟨x, hx⟩ := F.surjective v
  rcases x with ⟨⟨a, b⟩, w⟩
  rw [← hx, hj a b w]
  have hΦ (c d : U) (u : W) :
      (F.symm.trans ((l.prodCongr r).trans H)) (F ((c, d), u)) =
        H ((l (c, d), r u)) := by
    simp [LinearEquiv.trans_apply]
  rw [hΦ a b w, hΦ a (-b) 0, hl a b, hl a (-b),
    hg (g a) (g (D b)) (r w)]
  simp

end BMSZ.Theory.LeviExtension.Effective
