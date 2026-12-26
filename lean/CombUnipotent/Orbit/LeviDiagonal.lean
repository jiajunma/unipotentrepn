import CombUnipotent.Orbit.GeometricInduction

/-! # The concrete Levi embedding in Witt coordinates -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {xs bs : DualPart}
  (hp : Isotropic C P) (A : Module.End ℂ P) (N : Module.End ℂ (middle C P))

def partnerEnd : Module.End ℂ (opposite C P) :=
  -(hp.dualPartner.symm.toLinearMap ∘ₗ A.dualMap ∘ₗ hp.dualPartner.toLinearMap)

theorem partner_end (x : P) (w : opposite C P) :
    pair C P x (hp.partnerEnd A w) = -pair C P (A x) w := by
  change hp.dualPartner (hp.partnerEnd A w) x = _
  rw [partnerEnd,LinearMap.neg_apply,map_neg,comp_apply,LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rfl

def diagonal : Module.End ℂ V :=
  hp.coordinates.conj (A.prodMap (N.prodMap (hp.partnerEnd A)))

theorem diagonal_apply (x : Blocks C P) :
    hp.diagonal A N (hp.coordinates x) =
      hp.coordinates (A x.1,N x.2.1,hp.partnerEnd A x.2.2) := by
  change hp.coordinates ((A.prodMap (N.prodMap (hp.partnerEnd A))) (hp.coordinates.symm _)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem diagonal_left (x : P) : hp.diagonal A N x = A x := by
  simpa [coordinates_apply] using hp.diagonal_apply A N (x,0,0)

theorem diagonal_middle (x : middle C P) : hp.diagonal A N x = N x := by
  simpa [coordinates_apply] using hp.diagonal_apply A N (0,x,0)

theorem diagonal_stable : ∀ x ∈ P, hp.diagonal A N x ∈ P :=
  fun x hx ↦ (hp.diagonal_left A N ⟨x,hx⟩).symm ▸ (A ⟨x,hx⟩).prop

variable {N}

theorem diagonal_skew (hn : N ∈ hp.adapted.space.g) : hp.diagonal A N ∈ C.g := by
  intro x y
  obtain ⟨x,rfl⟩ := hp.coordinates.surjective x
  obtain ⟨y,rfl⟩ := hp.coordinates.surjective y
  rw [diagonal_apply,diagonal_apply,hp.bilinear,hp.bilinear]
  simp only [Parabolic.witt,hp.partner_end]
  rw [eq_neg_of_add_eq_zero_left (hn x.2.1 y.2.1),mul_neg]
  abel

theorem mid_diagonal (hn : N ∈ hp.adapted.space.g) :
    hp.mid (hp.diagonal_skew A hn) (hp.diagonal_stable A N) = N := by
  ext x
  have h := hp.mid_mod (hp.diagonal_skew A hn) (hp.diagonal_stable A N) x
  rw [hp.diagonal_middle] at h
  exact (sub_eq_zero.mp (Submodule.disjoint_def.mp hp.middle_disjoint _ h
    ((middle C P).sub_mem (N x).prop (Subtype.property _)))).symm

theorem diagonal_flag (hn : N ∈ hp.adapted.space.g) (hx : HasColumns N xs)
    (hb : HasColumns A bs) : Flag C (hp.diagonal A N) xs bs P := by
  have he : (hp.diagonal A N).restrict (hp.diagonal_stable A N) = A := by
    ext x; exact hp.diagonal_left A N x
  rw [blocks_iff (hp.diagonal_skew A hn)]
  refine ⟨hp.null,hp.diagonal_stable A N,by rwa [he],?_⟩
  have hi := hp.mid_diagonal A hn
  have ht := (hi.symm ▸ hx : HasColumns (hp.mid (hp.diagonal_skew A hn) (hp.diagonal_stable A N)) xs)
  simpa [mid] using ht.conj hp.middleEquiv

end BMSZ.Orbit.Isotropic
