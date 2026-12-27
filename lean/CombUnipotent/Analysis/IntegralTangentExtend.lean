import CombUnipotent.Classical.Descent
import CombUnipotent.Classical.Cartan
import CombUnipotent.Orbit.Rank

/-! # Skew extension on a possibly degenerate subspace -/

noncomputable section
namespace BMSZ.ClassicalSpace.MomentTangent
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f b : V →ₗ[ℂ] W}

omit [FiniteDimensional ℂ W] in
theorem move (C : ClassicalSpace V) (a : Module.End ℂ V) (x y : V) :
    C.B (C.bilAdjoint C a x) y = C.B x (a y) := by
  rw [C.B_swap y,C.bilAdjoint_spec,C.B_swap x,← mul_assoc,C.ε_sq,one_mul]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem inner_inverse (m : W →ₗ[ℂ] V) : ∃ q : V →ₗ[ℂ] W, ∀ w, m (q (m w)) = m w := by
  obtain ⟨T,ht⟩ := m.range.exists_isCompl
  have he : Function.Surjective m.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨s,hs⟩ := m.rangeRestrict.exists_rightInverse_of_surjective (range_eq_top.mpr he)
  refine ⟨s.comp (m.range.projectionOnto T ht),fun w ↦ ?_⟩
  change m (s ((m.range.projectionOnto T ht) (m.rangeRestrict w))) = _
  rw [Submodule.projectionOnto_apply_left]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (m.rangeRestrict w))

/- No nondegeneracy of the range is necessary. -/
omit [FiniteDimensional ℂ W] in
theorem extend {m l : W →ₗ[ℂ] V} (hk : ker m ≤ ker l)
    (hs : ∀ y z, C.B (l y) (m z) + C.B (m y) (l z) = 0) :
    ∃ a ∈ C.g, ∀ y, a (m y) = l y := by
  obtain ⟨q,hq⟩ := inner_inverse m
  let p := m.comp q
  let t := l.comp q
  have ht (y : W) : t (m y) = l y := by
    have hz : q (m y) - y ∈ ker m := mem_ker.mpr (by rw [map_sub,hq,sub_self])
    exact sub_eq_zero.mp ((map_sub l _ _).symm.trans (mem_ker.mp (hk hz)))
  refine ⟨t - C.bilAdjoint C t - (C.bilAdjoint C p).comp t,?_,?_⟩
  · intro x y
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,move,bilAdjoint_spec]
    have hz : C.B (t x) (p y) + C.B (p x) (t y) = 0 := hs (q x) (q y)
    linear_combination -hz
  · intro y
    apply C.form_ext_right
    intro x
    rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply (C.bilAdjoint C p),ht,map_sub,map_sub,C.bilAdjoint_spec,
      C.bilAdjoint_spec]
    have hz : C.B (t x) (m y) + C.B (p x) (l y) = 0 := hs (q x) y
    linear_combination -hz

end BMSZ.ClassicalSpace.MomentTangent
