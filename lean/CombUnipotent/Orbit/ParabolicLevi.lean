import CombUnipotent.Orbit.ParabolicLift

/-! # The real diagonal subgroup in Appendix A -/

noncomputable section
namespace BMSZ.Orbit.Parabolic
open Module LinearMap ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {H : ClassicalSpace (U × V × W)} {N : Module.End ℂ V} {A A' : V →ₗ[ℂ] U}
  {T T' : W →ₗ[ℂ] U} {s : Kind}

namespace WittData
variable (Z : WittData C D H)
variable [FiniteDimensional ℂ V]
variable {f : U ≃ₗ[ℂ] U} {g : V ≃ₗ[ℂ] V} {k : W ≃ₗ[ℂ] W}

omit Z in
theorem off_diagonal_move (hg : Preserves C C g) (hp : ∀ u w, D (f u) (k w) = D u w)
    (ha : ∀ v, A' (g v) = f (A v)) (w : W) :
    offDiagonal C D A' (k w) = g (offDiagonal C D A w) := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.2
  intro v
  obtain ⟨x,rfl⟩ := g.surjective v
  rw [map_sub,hg.form,offDiagonal_spec,offDiagonal_spec,ha,hp,sub_self]

theorem diagonal_over (hf : Intertwines Z.left Z.left f.toLinearMap)
    (hg : Conjugate C C N N g) (hk : Intertwines Z.right Z.right k.toLinearMap)
    (hp : ∀ u w, D (f u) (k w) = D u w)
    (ha : ∀ v, A' (g v) = f (A v)) (ht : ∀ w, T' (k w) = f (T w)) :
    Over H (assemble C D N A T).block (assemble C D N A' T').block := by
  let e := f.prodCongr (g.prodCongr k)
  have he (x) : e x = (f x.1,g x.2.1,k x.2.2) := rfl
  have hl (u) : Z.left (f u) = f (Z.left u) := hf u
  have hr (w) : Z.right (k w) = k (Z.right w) := hk w
  refine ⟨e,⟨⟨rfl,rfl,?_,?_⟩,?_⟩,?_⟩
  · intro x y
    simp only [Z.form,witt,he,hp,hg.form]
  · intro x
    simp only [he,Z.action,hl,hr,hg.real]
  · intro x
    simp only [he,assemble,block_apply,ha,ht,hg.act,off_diagonal_move hg.toPreserves hp ha,
      map_add,map_zero]
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change e y ∈ axis U V W
      apply mem_axis.mpr
      simp [he,mem_axis.mp hy]
    · intro hx
      refine ⟨(f.symm x.1,0,0),mem_axis.mpr rfl,?_⟩
      change e _ = x
      rw [he]
      simp
      exact Prod.ext rfl (mem_axis.mp hx).symm

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

theorem lift_corner (hs : RowType C s 0) (ha : Intertwines C.J Z.left A)
    (hc : CornerOrbit D (Z.off_real ha).ker T T') (N : Module.End ℂ V) :
    ∃ B : W →ₗ[ℂ] U, Over H (assemble C D N A T).block (assemble C D N A B).block ∧
      ∀ w ∈ ker (offDiagonal C D A), ∀ z ∈ ker (offDiagonal C D A), D (B w) z = D (T' w) z := by
  obtain ⟨c,hc,hT⟩ := hc
  obtain ⟨k,hk,he,hi⟩ := extend_kernel (Z.right_sq hs) (Z.off_real ha).ker c hc
  obtain ⟨f,hf,hp⟩ := Z.dual_lift hs k hk
  have hf' (v) : A v = f (A v) := by
    apply sub_eq_zero.mp
    apply Z.perfect
    intro w
    obtain ⟨z,rfl⟩ := k.surjective w
    have h := offDiagonal_spec C D A v (k z - z)
    rw [mem_ker.mp (hi z),map_zero,eq_neg_iff_add_eq_zero,map_sub,zero_add] at h
    rw [map_sub,LinearMap.sub_apply,hp,h]
  let B := f.toLinearMap ∘ₗ T ∘ₗ k.symm.toLinearMap
  have hb (w) : B (k w) = f (T w) := by
    change f (T (k.symm (k w))) = _
    rw [k.symm_apply_apply]
  refine ⟨B,Z.diagonal_over hf ⟨Preserves.refl C,fun _ ↦ rfl⟩ hk hp hf' hb,?_⟩
  intro w hw z hz
  have h (x y : ker (offDiagonal C D A)) : D (B (c x)) (c y) = D (T' (c x)) (c y) := by
    rw [hT,← he,← he,hb,hp]
  obtain ⟨x,hx⟩ := c.surjective ⟨w,hw⟩
  obtain ⟨y,hy⟩ := c.surjective ⟨z,hz⟩
  simpa only [hx,hy] using h x y

end WittData
end BMSZ.Orbit.Parabolic
