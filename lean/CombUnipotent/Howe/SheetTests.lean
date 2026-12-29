import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.Howe.CompactTests

/-!
# Restriction of finite multiplicities to the real compact form

Given any finite-dimensional compact test, take a quotient with the
smallest kernel among maps to restrictions of rational representations.
A product argument shows that every map to the given module factors
through this quotient. The test itself need not extend to the cover.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

open LinearMap
variable [FiniteDimensional ℂ V] {r : G →* Module.End ℂ X}

/-- A finite-dimensional rational test controlling all maps from τ. -/
theorem restricted_test (hr : Rational s r) (hs : Sheet s) [FiniteDimensional ℂ Y]
    (τ : s.realCompact →* Module.End ℂ Y) :
    ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : FiniteDimensional ℂ Z)
      (u : G →* Module.End ℂ Z) (p : Y →ₗ[ℂ] Z), Rational s u ∧ Function.Surjective p ∧
      (∀ k : s.realCompact, ∀ y, p (τ k y) = u k.val (p y)) ∧
      ∀ f : Y →ₗ[ℂ] X, (∀ k : s.realCompact, ∀ y, f (τ k y) = r k.val (f y)) →
        ker p ≤ ker f := by
  let A : Set (Submodule ℂ Y) := {N |
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Module ℂ B)
      (t : G →* Module.End ℂ B) (q : Y →ₗ[ℂ] B), Rational s t ∧
      (∀ k : s.realCompact, ∀ y, q (τ k y) = t k.val (q y)) ∧ ker q = N}
  have h₀ : A.Nonempty :=
    ⟨_,X,inferInstance,inferInstance,r,0,hr,by intros; simp,rfl⟩
  obtain ⟨_,⟨B,_,_,t,q,ht,hq,rfl⟩,hm⟩ :=
    (wellFounded_lt (α := Submodule ℂ Y)).has_min A h₀
  have hU : ∀ g x, x ∈ range q → t g x ∈ range q := by
    apply ht.stable hs
    rintro k _ ⟨y,rfl⟩
    exact ⟨τ k y,hq k y⟩
  refine ⟨range q,inferInstance,inferInstance,inferInstance,restrictAction t (range q) hU,
    q.rangeRestrict,ht.restrict hU,range_eq_top.mp q.range_rangeRestrict,
    fun k y ↦ Subtype.ext (hq k y),?_⟩
  intro f hf
  have h : ker (q.prod f) ∈ A :=
    ⟨B × X,inferInstance,inferInstance,compactProduct t r,q.prod f,ht.product hr,
      fun k y ↦ Prod.ext (hq k y) (hf k y),rfl⟩
  rw [ker_rangeRestrict]
  have hl : ker (q.prod f) ≤ ker q := by rw [ker_prod]; exact inf_le_left
  rw [← hl.eq_or_lt.resolve_right (hm _ h)]
  rw [ker_prod]
  exact inf_le_right

theorem Rational.real_finiteTypes (hr : Rational s r) (hs : Sheet s)
    (hf : FiniteTypes r) : FiniteTypes (r.comp s.realCompact.subtype) := by
  intro Y _ _ _ τ
  obtain ⟨Z,_,_,_,u,p,hu,hp,he,hk⟩ := restricted_test hr hs τ
  obtain ⟨U,hU,hb⟩ := hf u
  obtain ⟨j,hj⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  refine ⟨U,hU,fun f h y ↦ ?_⟩
  let a := f.comp j
  have d (v : Y) : a (p v) = f v := by
    have h₀ : j (p v) - v ∈ ker p := by
      rw [mem_ker,map_sub,sub_eq_zero]
      exact DFunLike.congr_fun hj (p v)
    exact sub_eq_zero.mp (by simpa only [mem_ker,map_sub,a,LinearMap.comp_apply] using hk f h h₀)
  have e : ∀ k : s.realCompact, ∀ z, a (u k.val z) = r k.val (a z) := by
    intro k z
    obtain ⟨v,rfl⟩ := hp z
    rw [← he,d,d]
    exact h k v
  rw [← d]
  exact hb a (hu.intertwines hr hs a e) _

end BMSZ.AC
