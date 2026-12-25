import CombUnipotent.Orbit.CompactMatch

/-! # Extension of prescribed isometries of real isotropic subspaces -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Hermitian

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {P : Submodule ℂ V} {Q : Submodule ℂ W}

theorem cross_metric (hp : Isotropic C P) (x y : P) : C.h x (C.L y) = 0 := by
  rw [ClassicalSpace.h,C.comm,C.B_L,hp.null _ x.prop _ (hp.real _ y.prop)]

theorem pair_metric (hp : Isotropic C P) (x y z w : P) :
    C.h (x.val + C.L y) (z.val + C.L w) = C.h x z + C.h y w := by
  rw [FormGraph.add_both,hp.cross_metric,← C.h_conj z (C.L y),hp.cross_metric,C.h_L]
  simp

/-- Match P and its Cartan opposite LP simultaneously. -/
def pairMap (C : ClassicalSpace V) (D : ClassicalSpace W) (e : P ≃ₗ[ℂ] Q) :
    P × P →ₗ[ℂ] V × W where
  toFun p := (p.1.val + C.L p.2,(e p.1).val + D.L (e p.2))
  map_add' x y := by ext <;> simp <;> abel
  map_smul' a p := by ext <;> simp [smul_add]

theorem pairGraph (hp : Isotropic C P) (hq : Isotropic D Q)
    (he : C.ε = D.ε) (hd : C.d = D.d) {e : P ≃ₗ[ℂ] Q} (hm : MetricIso C D e) :
    FormGraph C D (range (pairMap C D e)) := by
  refine ⟨he,hd,?_,?_,?_⟩
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨(⟨_,hp.real _ x.prop⟩,⟨_,hp.real _ y.prop⟩),?_⟩
    simp only [pairMap,coe_mk,AddHom.coe_mk,map_add,C.comm,D.comm,
      hm.real x (hp.real _ x.prop),hm.real y (hp.real _ y.prop)]
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    refine ⟨(C.d • y,x),?_⟩
    simp [pairMap,C.L_sq,D.L_sq,hd,add_comm]
  · rintro _ ⟨⟨x,y⟩,rfl⟩ _ ⟨⟨z,w⟩,rfl⟩
    simp only [pairMap,coe_mk,AddHom.coe_mk,hp.pair_metric,hq.pair_metric,hm.metric]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem extend_metric (hp : Isotropic C P) (hq : Isotropic D Q)
    (he : C.ε = D.ε) (hd : C.d = D.d) (hz : C.gradingSignature = D.gradingSignature)
    {e : P ≃ₗ[ℂ] Q} (hm : MetricIso C D e) :
    ∃ f : V ≃ₗ[ℂ] W, CartanIso C D f ∧ ∀ x : P, f x = e x := by
  obtain ⟨f,hf,h⟩ := (hp.pairGraph hq he hd hm).extend hz
  refine ⟨f,hf,fun x ↦ ?_⟩
  simpa [pairMap] using h _ (mem_range_self (pairMap C D e) (x,0))

theorem conjugate (hp : Isotropic C P) (hq : Isotropic D Q)
    (he : C.ε = D.ε) (hd : C.d = D.d) (hz : C.gradingSignature = D.gradingSignature)
    (hk : finrank ℂ P = finrank ℂ Q) :
    ∃ f : V ≃ₗ[ℂ] W, CartanIso C D f ∧ P.map f.toLinearMap = Q := by
  obtain ⟨e,hm⟩ := MetricIso.exists_of_dim hp.real hq.real (by rw [he,hd]) hk
  obtain ⟨f,hf,heq⟩ := hp.extend_metric hq he hd hz hm
  refine ⟨f,hf,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (show f x = _ from heq ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).prop
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x,x.prop,(heq x).trans (congrArg Subtype.val hx)⟩

theorem compact_transitive {R : Submodule ℂ V} (hp : Isotropic C P) (hr : Isotropic C R)
    (hk : finrank ℂ P = finrank ℂ R) :
    ∃ f : V ≃ₗ[ℂ] V, f ∈ C.compactGroup ∧ P.map f.toLinearMap = R := by
  obtain ⟨f,hf,heq⟩ := hp.conjugate hr rfl rfl rfl hk
  exact ⟨f,hf.compact,heq⟩

end BMSZ.Orbit.Isotropic
