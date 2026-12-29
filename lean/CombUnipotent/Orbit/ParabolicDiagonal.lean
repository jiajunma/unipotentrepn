import CombUnipotent.Orbit.CornerReduction

/-!
# The diagonal factors of an isometry fixing the first summand

The first and third factors are contragredient for the given pairing.
The middle map is the induced isometry on the perpendicular quotient.
For an intertwiner of blocks with the same middle operator it lies in
the real centralizer, as required by the action of Appendix A.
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

theorem Over.symm {X Y : Module.End ℂ (U × V × W)} (h : Over H X Y) :
    Over H Y X := by
  obtain ⟨e,he,ha⟩ := h
  refine ⟨e.symm,he.symm,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [← ha] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact (show e.symm (e z) ∈ axis U V W by simpa using hz)
  · intro hx
    refine ⟨e x,?_,e.symm_apply_apply x⟩
    rw [← ha]
    exact ⟨x,hx,rfl⟩

/-- The maps induced on the successive quotients of the Witt flag. -/
structure Diagonal (Z : WittData C D H) (e : (U × V × W) ≃ₗ[ℂ] (U × V × W))
    (f : U ≃ₗ[ℂ] U) (g : V ≃ₗ[ℂ] V) (k : W ≃ₗ[ℂ] W) : Prop where
  first : ∀ u, e (u,0,0) = (f u,0,0)
  middle : ∀ u v, (e (u,v,0)).2.1 = g v
  last : ∀ x, (e x).2.2 = k x.2.2
  pair : ∀ u w, D (f u) (k w) = D u w
  left : Intertwines Z.left Z.left f.toLinearMap
  centre : Preserves C C g
  right : Intertwines Z.right Z.right k.toLinearMap

namespace WittData
variable (Z : WittData C D H)
variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem diagonal {e : (U × V × W) ≃ₗ[ℂ] (U × V × W)} (he : Preserves H H e)
    (ha : (axis U V W).map e.toLinearMap = axis U V W) :
    ∃ f g k, Diagonal Z e f g k := by
  let F := fst ℂ U (V × W) ∘ₗ e.toLinearMap ∘ₗ inl ℂ U (V × W)
  have hF (u) : e (u,0,0) = (F u,0,0) := by
    refine Prod.ext rfl ?_
    apply mem_axis.mp
    rw [← ha]
    exact ⟨(u,0,0),mem_axis.mpr rfl,rfl⟩
  have hi : Function.Injective F := by
    intro u v huv
    have h : e (u,0,0) = e (v,0,0) := by rw [hF,hF,huv]
    exact congrArg Prod.fst (e.injective h)
  let f := LinearEquiv.ofBijective F
    ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  have hf (u) : e (u,0,0) = (f u,0,0) := hF u
  have hpair (u) (x) : D (f u) (e x).2.2 = D u x.2.2 := by
    simpa only [hf,Z.form,witt,map_zero,LinearMap.zero_apply,mul_zero,add_zero] using
      he.form (u,0,0) x
  let K := snd ℂ V W ∘ₗ snd ℂ U (V × W) ∘ₗ e.toLinearMap ∘ₗ
    inr ℂ U (V × W) ∘ₗ inr ℂ V W
  have hK (u w) : D (f u) (K w) = D u w := hpair u (0,0,w)
  have hk : Function.Injective K := ker_eq_bot.mp <| eq_bot_iff.mpr fun w hw ↦
    Z.dual _ fun u ↦ by rw [← hK,mem_ker.mp hw,map_zero]
  let k := LinearEquiv.ofBijective K
    ⟨hk,(injective_iff_surjective_of_finrank_eq_finrank rfl).mp hk⟩
  have hl (x) : (e x).2.2 = k x.2.2 := by
    apply sub_eq_zero.mp
    apply Z.dual
    intro u
    obtain ⟨v,rfl⟩ := f.surjective u
    rw [map_sub,hpair,show k x.2.2 = K x.2.2 from rfl,hK,sub_self]
  let M := fst ℂ V W ∘ₗ snd ℂ U (V × W) ∘ₗ e.toLinearMap ∘ₗ
    inr ℂ U (V × W) ∘ₗ inl ℂ V W
  have hm (u v) : (e (u,v,0)).2.1 = M v := by
    rw [show (u,v,(0 : W)) = ((u,0,0) : U × V × W) + (0,v,0) by simp,map_add,hf]
    exact zero_add _
  have hM (v w) : C.B (M v) (M w) = C.B v w := by
    simpa [Z.form,witt,hl,hm] using he.form (0,v,0) (0,w,0)
  have hj : Function.Injective M := ker_eq_bot.mp <| eq_bot_iff.mpr fun v hv ↦
    C.nondegenerate.1 _ fun w ↦ by rw [← hM,mem_ker.mp hv,map_zero,LinearMap.zero_apply]
  let g := LinearEquiv.ofBijective M
    ⟨hj,(injective_iff_surjective_of_finrank_eq_finrank rfl).mp hj⟩
  refine ⟨f,g,k,hf,hm,hl,hK,?_,⟨rfl,rfl,hM,?_⟩,?_⟩
  · intro u
    simpa [Z.action,hf] using congrArg Prod.fst (he.real (u,0,0))
  · intro v
    change C.J (M v) = M (C.J v)
    simpa [Z.action,hm] using congrArg (fun x ↦ x.2.1) (he.real (0,v,0))
  · intro w
    simpa [Z.action,hl] using congrArg (fun x ↦ x.2.2) (he.real (0,0,w))

end WittData
end BMSZ.Orbit.Parabolic
