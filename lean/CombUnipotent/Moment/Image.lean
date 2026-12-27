import CombUnipotent.Moment.Complement

/-! # Identifying two nondegenerate images with the same pulled back form -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Space

variable {ε d : ℂ} {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

variable {f g : V →ₗ[ℂ] W}

def imageMap (hk : ker f = ker g) : range f ≃ₗ[ℂ] range g :=
  (f.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans g.quotKerEquivRange

theorem imageMap_apply (hk : ker f = ker g) (x : V) :
    imageMap hk (f.rangeRestrict x) = g.rangeRestrict x := by
  have hx : f.quotKerEquivRange.symm (f.rangeRestrict x) = Submodule.Quotient.mk x :=
    f.quotKerEquivRange.symm_apply_eq.mpr (Subtype.ext (f.quotKerEquivRange_apply_mk x).symm)
  rw [imageMap,LinearEquiv.trans_apply,LinearEquiv.trans_apply,hx,
    Submodule.quotEquivOfEq_mk]
  exact Subtype.ext (g.quotKerEquivRange_apply_mk x)

variable (D : Space ε d W) {S : Module.End ℂ V}

theorem range_regular (hf : ∀ x, D.S (f x) = f (S x))
    (hn : (D.B.restrict (range f)).Nondegenerate) : D.Regular (range f) := by
  refine ⟨?_,hn⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨S x,(hf x).symm⟩

theorem gram_ker (hf : (D.B.restrict (range f)).Nondegenerate)
    (hg : (D.B.restrict (range g)).Nondegenerate)
    (he : ∀ x y, D.B (f x) (f y) = D.B (g x) (g y)) : ker f = ker g := by
  ext x
  rw [mem_ker,mem_ker]
  constructor
  · intro hx
    apply congrArg Subtype.val (a₁ := g.rangeRestrict x) (a₂ := 0)
    apply hg.2
    rintro ⟨_,y,rfl⟩
    change D.B (g y) (g x) = 0
    rw [← he,hx,map_zero]
  · intro hx
    apply congrArg Subtype.val (a₁ := f.rangeRestrict x) (a₂ := 0)
    apply hf.2
    rintro ⟨_,y,rfl⟩
    change D.B (f y) (f x) = 0
    rw [he,hx,map_zero]

theorem gram_move [FiniteDimensional ℂ W]
    (hf : ∀ x, D.S (f x) = f (S x)) (hg : ∀ x, D.S (g x) = g (S x))
    (hn : (D.B.restrict (range f)).Nondegenerate) (hm : (D.B.restrict (range g)).Nondegenerate)
    (he : ∀ x y, D.B (f x) (f y) = D.B (g x) (g y)) :
    ∃ u : W ≃ₗ[ℂ] W, D.Isometry D u ∧ ∀ x, u (f x) = g x := by
  have hk := D.gram_ker hn hm he
  have hp := D.range_regular hf hn
  have hq := D.range_regular hg hm
  have hu : hp.space.Isometry hq.space (imageMap hk) := by
    constructor
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      change D.B (imageMap hk (f.rangeRestrict x)) (imageMap hk (f.rangeRestrict y)) = _
      rw [imageMap_apply,imageMap_apply]
      exact (he _ _).symm
    · rintro ⟨_,x,rfl⟩
      have hs : hp.space.S (f.rangeRestrict x) = f.rangeRestrict (S x) := Subtype.ext (hf x)
      change hq.space.S (imageMap hk (f.rangeRestrict x)) =
        imageMap hk (hp.space.S (f.rangeRestrict x))
      rw [hs,imageMap_apply,imageMap_apply]
      exact Subtype.ext (hg x)
  obtain ⟨u,hu,hh⟩ := hp.extend hq _ hu
  exact ⟨u,hu,fun x ↦ (hh (f.rangeRestrict x)).trans
    (congrArg Subtype.val (imageMap_apply hk x))⟩

end Space

end BMSZ.Moment
