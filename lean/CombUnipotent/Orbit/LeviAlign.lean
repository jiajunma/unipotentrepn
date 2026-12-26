import CombUnipotent.Orbit.LeviFibre

/-! # Matching the prescribed diagonal blocks without changing ambient ranks -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T S : Module.End ℂ V} {P : Submodule ℂ V} {xs bs : DualPart}

theorem Isotropic.align (hp : Isotropic C P) (ht : T ∈ C.g) (hu : S ∈ C.g)
    (ha : Flag C T xs bs P) (hb : Flag C S xs bs P) :
    ∃ f ∈ C.isometryGroup, P.map f.toLinearMap = P ∧ SameBlocks C P (f.conj T) S := by
  obtain ⟨a,ha'⟩ := (Jordan.similar_iff ha.block).mpr hb.block
  obtain ⟨b,hb',hb''⟩ := (nilpotent_isometry rfl (hp.mid_skew ht ha.invariant)
    (hp.mid_skew hu hb.invariant) (hp.mid_columns ht ha)).mpr (hp.mid_columns hu hb)
  obtain ⟨f,hf,h₁,h₂⟩ := hp.levi_lift a (b := b) hb'
  have hi (x) : (f.conj T) (f x) = f (T x) := by
    change f (T (f.symm (f x))) = _
    rw [f.symm_apply_apply]
  have hm : ∀ x ∈ P, f x ∈ P :=
    fun x hx ↦ (h₁ ⟨x,hx⟩).symm ▸ (a ⟨x,hx⟩).prop
  have hk : P.map f.toLinearMap = P :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr hm) (f.finrank_map_eq P)
  have hx (x : P) : (f.conj T) x = S x := by
    obtain ⟨x,rfl⟩ := a.surjective x
    rw [← h₁,hi,h₁]
    exact (h₁ (T.restrict ha.invariant x)).trans (congrArg Subtype.val (ha' x).symm)
  have hy (y : Isotropic.middle C P) : (f.conj T) y - S y ∈ P := by
    obtain ⟨y,rfl⟩ := b.surjective y
    have h := hm _ (hp.mid_mod ht ha.invariant y)
    rw [map_sub,h₂,← hb''] at h
    have hk' := P.sub_mem h (hp.mid_mod hu hb.invariant (b y))
    rw [sub_sub_sub_cancel_right] at hk'
    rw [← h₂,hi,h₂]
    exact hk'
  refine ⟨f,hf,hk,fun x hu ↦ hx ⟨x,hu⟩,fun x hu ↦ ?_⟩
  obtain ⟨u,y,rfl⟩ := hp.split_perp hu
  rw [map_add,map_add,hx,add_sub_add_left_eq_sub]
  exact hy y

end BMSZ.Orbit
