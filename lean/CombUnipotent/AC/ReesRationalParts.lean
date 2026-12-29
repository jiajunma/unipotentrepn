import CombUnipotent.AC.ReesRationalImage

/-! # Restriction to invariant subspaces and sums of rational cover actions
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q}
    {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {v : G → Module.End ℂ M} {w : G → Module.End ℂ N}

theorem rational_trivial [Subsingleton M] : Rational s v := by
  intro x
  exact ⟨_,_,Expression.constant (0 : M),Expression.constant (0 : M),
    fun _ ↦ Subsingleton.elim _ _⟩

theorem rational_sub (hw : Rational s w) (i : M →ₗ[ℂ] N) (hi : Function.Injective i)
    (e : ∀ g x, i (v g x) = w g (i x)) : Rational s v := by
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  intro x
  obtain ⟨A,B,ha,hb,h⟩ := hw (i x)
  refine ⟨_,_,ha.post p,hb.post p,fun g ↦ ?_⟩
  have hz : p (w g (i x)) = v g x := by
    rw [← e]
    exact DFunLike.congr_fun hp _
  have he := congrArg p (h g)
  rw [map_smul,hz,map_add,map_smul] at he
  exact he

theorem rational_sum (hv : Rational s v) (hw : Rational s w)
    (k : G → Module.End ℂ (M × N)) (he : ∀ g x y, k g (x,y) = (v g x,w g y)) :
    Rational s k := by
  rintro ⟨x,y⟩
  obtain ⟨A,B,ha,hb,h⟩ := hv x
  obtain ⟨C,D,hc,hd,h'⟩ := hw y
  let i := LinearMap.inl ℂ M N
  let j := LinearMap.inr ℂ M N
  refine ⟨_,_,(ha.post i).add (hc.post j),(hb.post i).add (hd.post j),fun g ↦ ?_⟩
  rw [he]
  apply Prod.ext
  · simpa [i,j] using h g
  · simpa [i,j] using h' g

end BMSZ.AC.Rees
