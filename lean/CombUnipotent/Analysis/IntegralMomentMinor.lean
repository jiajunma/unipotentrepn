import CombUnipotent.Orbit.Rank
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Separating the final orbit from the smaller moment maps by a minor -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit
open scoped Classical

namespace Moment
open LinearMap Module

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

/-- The linear coordinate functions generate the polynomial functions
on endomorphisms. Redundant generators cause no problem in this test. -/
abbrev Poly (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  MvPolynomial (Module.Dual ℂ (Module.End ℂ V)) ℂ

def ev (x : Module.End ℂ V) : Poly V →+* ℂ :=
  MvPolynomial.eval (fun a ↦ a x)

theorem minor [FiniteDimensional ℂ U] (p : V →ₗ[ℂ] U) (q : U →ₗ[ℂ] V) :
    ∃ F : Poly V, ∀ x, ev x F = LinearMap.det (p.comp (x.comp q)) := by
  let b := Module.finBasis ℂ U
  let a (i j : Fin (finrank ℂ U)) : Module.Dual ℂ (Module.End ℂ V) :=
    { toFun x := b.repr (p (x (q (b j)))) i
      map_add' x y := by simp
      map_smul' c x := by simp }
  let M := Matrix.of (fun i j ↦ MvPolynomial.X (R := ℂ) (a i j))
  refine ⟨M.det,fun x ↦ ?_⟩
  rw [RingHom.map_det,← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  exact MvPolynomial.eval_X (a i j)

theorem minor_zero [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
    (h : finrank ℂ W < finrank ℂ U)
    (p : V →ₗ[ℂ] U) (q : U →ₗ[ℂ] V) (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V) :
    LinearMap.det (p.comp ((b.comp a).comp q)) = 0 := by
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hk
  apply (not_le.mpr h)
  apply LinearMap.finrank_le_finrank_of_injective (f := a.comp q)
  intro u v he
  apply LinearMap.ker_eq_bot.mp hk
  exact congrArg (fun y ↦ p (b y)) he

theorem section_on_range (x : Module.End ℂ V) :
    ∃ (p : V →ₗ[ℂ] x.range) (q : x.range →ₗ[ℂ] V), p.comp (x.comp q) = LinearMap.id := by
  have hs : Function.Surjective x.rangeRestrict := by
    rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩
  obtain ⟨q,hq⟩ := x.rangeRestrict.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  obtain ⟨p,hp⟩ := x.range.subtype.exists_leftInverse_of_injective x.range.ker_subtype
  refine ⟨p,q,?_⟩
  ext1 r
  have he : x (q r) = r.val := congrArg Subtype.val (DFunLike.congr_fun hq r)
  change p (x (q r)) = r
  rw [he]
  exact DFunLike.congr_fun hp r

theorem separate [FiniteDimensional ℂ V] (x : Module.End ℂ V) :
    ∃ F : Poly V, ev x F = 1 ∧ ∀ y : Module.End ℂ V, finrank ℂ y.range < finrank ℂ x.range → ev y F = 0 := by
  obtain ⟨p,q,hpq⟩ := section_on_range x
  obtain ⟨F,h⟩ := minor p q
  refine ⟨F,by rw [h,hpq,LinearMap.det_id],fun y hy ↦ ?_⟩
  rw [h]
  exact minor_zero hy p q y.rangeRestrict y.range.subtype

end Moment

end BMSZ.Analysis.SectionTen
