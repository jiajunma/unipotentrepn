import CombUnipotent.Orbit.LeviMiddle

/-! # Extending the two Levi isomorphisms to the given quadratic or symplectic space -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V}

def dualPartner (hp : Isotropic C P) : opposite C P ≃ₗ[ℂ] Dual ℂ P := by
  have hi : Function.Injective (pair C P).flip := ker_eq_bot.mp <| eq_bot_iff.mpr fun w hw ↦
    hp.wittData.dual w fun u ↦ LinearMap.congr_fun (mem_ker.mp hw) u
  have hd : finrank ℂ (opposite C P) = finrank ℂ (Dual ℂ P) := by
    rw [Subspace.dual_finrank_eq,opposite_dim]
  exact LinearEquiv.ofBijective (pair C P).flip
    ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def partnerAction (hp : Isotropic C P) (a : P ≃ₗ[ℂ] P) : opposite C P ≃ₗ[ℂ] opposite C P :=
  (hp.dualPartner.trans a.symm.dualMap).trans hp.dualPartner.symm

theorem partner_action (hp : Isotropic C P) (a : P ≃ₗ[ℂ] P) (x : P) (w : opposite C P) :
    pair C P (a x) (hp.partnerAction a w) = pair C P x w := by
  change hp.dualPartner (hp.partnerAction a w) (a x) = _
  rw [partnerAction,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.trans_apply]
  change hp.dualPartner w (a.symm (a x)) = _
  rw [a.symm_apply_apply]
  rfl

theorem levi_lift (hp : Isotropic C P) (a : P ≃ₗ[ℂ] P)
    {b : middle C P ≃ₗ[ℂ] middle C P} (hb : b ∈ hp.adapted.space.isometryGroup) :
    ∃ f ∈ C.isometryGroup, (∀ x : P, f x = a x) ∧ (∀ y : middle C P, f y = b y) := by
  let g := a.prodCongr (b.prodCongr (hp.partnerAction a))
  let f := (hp.coordinates.symm.trans g).trans hp.coordinates
  have he (x) : f (hp.coordinates x) = hp.coordinates (g x) := by simp [f]
  refine ⟨f,?_,?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := hp.coordinates.surjective x
    obtain ⟨y,rfl⟩ := hp.coordinates.surjective y
    rw [he,he,hp.bilinear,hp.bilinear]
    simp only [Parabolic.witt,g,LinearEquiv.prodCongr_apply,hp.partner_action]
    rw [hb]
  · intro x
    simpa [g,coordinates_apply] using he (x,0,0)
  · intro y
    simpa [g,coordinates_apply] using he (0,y,0)

end BMSZ.Orbit.Isotropic
