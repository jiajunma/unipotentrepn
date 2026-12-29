import CombUnipotent.Orbit.ParabolicCornerOrbit

/-!
# Lifting the kernel general linear group to the parabolic

Extend an automorphism of a stable kernel by the identity on a stable
complement. The pairing determines the contragredient first factor.
Both statements work for real and quaternionic structures.
-/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

variable [FiniteDimensional ℂ W]

theorem extend_kernel {K : Submodule ℂ W} {J : W →ₗ⋆[ℂ] W}
    {q : Bool} (hj : JSquare q J) (hK : Hermitian.Stable J K)
    (k : K ≃ₗ[ℂ] K) (hk : Intertwines hK.op hK.op k.toLinearMap) :
    ∃ d : W ≃ₗ[ℂ] W, Intertwines J J d.toLinearMap ∧
      (∀ x : K, d x = k x) ∧ ∀ w, d w - w ∈ K := by
  obtain ⟨p,hp,hi,he⟩ := hj.projection hK
  let r := p.codRestrict K hi
  let L : Module.End ℂ W := (1 - p) + K.subtype ∘ₗ k.toLinearMap ∘ₗ r
  have hl (w) : L w = w - p w + (k (r w) : W) := rfl
  have hm (w) : L w - w ∈ K := by
    rw [hl,show w - p w + (k (r w) : W) - w = (k (r w) : W) - p w by abel]
    exact K.sub_mem (k (r w)).prop (hi w)
  have hr (x : K) : L x = k x := by
    have hh : r x = x := Subtype.ext (he x x.prop)
    rw [hl,he x x.prop,hh,sub_self,zero_add]
  have hi' : Function.Injective L := ker_eq_bot.mp <| eq_bot_iff.mpr fun w hw ↦ by
    have hkw := hm w
    rw [mem_ker.mp hw,zero_sub,neg_mem_iff] at hkw
    have h : k ⟨w,hkw⟩ = 0 := Subtype.ext ((hr ⟨w,hkw⟩).symm.trans (mem_ker.mp hw))
    exact congrArg Subtype.val (k.map_eq_zero_iff.mp h)
  let d := LinearEquiv.ofBijective L
    ⟨hi',(injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi'⟩
  refine ⟨d,?_,hr,hm⟩
  intro w
  have hj' : r (J w) = hK.op (r w) := Subtype.ext (hp w).symm
  have hk' : J (k (r w)) = k (hK.op (r w)) := congrArg Subtype.val (hk (r w))
  change J (L w) = L (J w)
  rw [hl,hl,map_add,map_sub,hp,hj',hk']

namespace WittData

variable [FiniteDimensional ℂ U] (Z : WittData C D H)

theorem dual_lift (hs : RowType C s 0) (k : W ≃ₗ[ℂ] W)
    (hk : Intertwines Z.right Z.right k.toLinearMap) :
    ∃ f : U ≃ₗ[ℂ] U, Intertwines Z.left Z.left f.toLinearMap ∧ ∀ u w, D (f u) (k w) = D u w := by
  have hi : Function.Injective D := ker_eq_bot.mp <| eq_bot_iff.mpr fun u hu ↦
    Z.perfect _ (fun w ↦ LinearMap.congr_fun (mem_ker.mp hu) w)
  have hd : finrank ℂ U = finrank ℂ (Dual ℂ W) := by rw [Subspace.dual_finrank_eq,Z.dim]
  let e := LinearEquiv.ofBijective D ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  let f := (e.trans k.symm.dualMap).trans e.symm
  have hf (u w) : D (f u) (k w) = D u w := by
    change e (e.symm (k.symm.dualMap (e u))) (k w) = _
    rw [e.apply_symm_apply]
    change e u (k.symm (k w)) = _
    rw [k.symm_apply_apply]
    rfl
  refine ⟨f,?_,hf⟩
  intro u
  apply sub_eq_zero.mp
  apply Z.perfect
  intro w
  obtain ⟨v,rfl⟩ := k.surjective w
  obtain ⟨x,rfl⟩ := (Z.right_sq hs).surjective v
  have hk' : Z.right (k x) = k (Z.right x) := hk x
  change D (Z.left (f u) - f (Z.left u)) (k (Z.right x)) = 0
  rw [map_sub,LinearMap.sub_apply,hf,← hk',Z.pairing,Z.pairing,hf,sub_self]

end WittData
end BMSZ.Orbit.Parabolic
