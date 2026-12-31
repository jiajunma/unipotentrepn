import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # The transported Witt frame intertwines Q.S -/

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

/-- The transported Witt frame intertwines Q.S. -/
theorem pencil_orbit_target (hd : ∀ u, D (D u) = u) (hs : ∀ a b w, Q.S (F ((a,b),w)) = F ((D b,D a),R w)) (ht : ∀ (a b : E) (w : middle Q E), Q.S (H ((a,b),w)) = H ((b,a),hE.adapted.space.S w)) (g : U ≃ₗ[ℂ] ↥E) (l : (U × U) ≃ₗ[ℂ] (↥E × ↥E)) (r : W ≃ₗ[ℂ] ↥(middle Q E)) (hl : ∀ a b, l (a,b) = (g a,g (D b))) (hm : ∀ w, hE.adapted.space.S (r w) = r (R w)) : ∀ v, Q.S ((F.symm.trans ((l.prodCongr r).trans H)) v) = (F.symm.trans ((l.prodCongr r).trans H)) (Q.S v) := by
  intro v
  obtain ⟨x, rfl⟩ := F.surjective v
  rcases x with ⟨⟨a, b⟩, w⟩
  have h1 :
      (F.symm.trans ((l.prodCongr r).trans H)) (F ((a, b), w)) =
        H ((g a, g (D b)), r w) := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change H (l (a, b), r w) = H ((g a, g (D b)), r w)
    rw [hl a b]
  have h2 :
      (F.symm.trans ((l.prodCongr r).trans H)) (F ((D b, D a), R w)) =
        H ((g (D b), g a), hE.adapted.space.S (r w)) := by
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change H (l (D b, D a), r (R w)) =
      H ((g (D b), g a), hE.adapted.space.S (r w))
    rw [hl (D b) (D a), hd a, ← hm w]
  calc
    Q.S ((F.symm.trans ((l.prodCongr r).trans H)) (F ((a, b), w))) =
        Q.S (H ((g a, g (D b)), r w)) := by rw [h1]
    _ = H ((g (D b), g a), hE.adapted.space.S (r w)) := ht _ _ _
    _ = (F.symm.trans ((l.prodCongr r).trans H)) (F ((D b, D a), R w)) := h2.symm
    _ = (F.symm.trans ((l.prodCongr r).trans H)) (Q.S (F ((a, b), w))) := by
      rw [hs a b w]

end BMSZ.Theory.LeviExtension.Effective
