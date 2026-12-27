import CombUnipotent.Analysis.IntegralGradedDifferential

/-! # Good filtrations of compact finite vectors and their quotient filtrations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

open MeasureTheory QuotientDual
variable {K D I V X Y : Type*} [Group K] [Group D] [Fintype I]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {i : K →* D} {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y}
  {P : Paths V D I} {F : Layers V X}

namespace Layers

/-- Good filtration of the compact finite vectors with complexified
operators computed from the given representation. -/
structure Good (P : Paths V D I) (i : K →* D) (t : D → X →L[ℂ] X)
    (F : Layers V X) : Prop where
  one : ∀ x, t 1 x = x
  mul : ∀ g h x, t (g*h) x = t g (t h x)
  differential : ∃ A : Differential P t, A.act = F.act
  stable : ∀ n k x, x ∈ F.space n → t (i k) x ∈ F.space n
  finite : ∀ n, FiniteDimensional ℂ (F.space n)
  exhaustive : ∀ x, FiniteOrbit i t x → ∃ n, x ∈ F.space n
  good : Module.Finite (Poly V) F.Gr

variable (h : Good P i t F)

def Good.hom (h : Good P i t F) : D →* (X →L[ℂ] X) where
  toFun := t
  map_one' := ContinuousLinearMap.ext h.one
  map_mul' g l := ContinuousLinearMap.ext (h.mul g l)

omit [IsTopologicalAddGroup X] in
include h in
theorem Good.exhausts (x : X) : FiniteOrbit i t x ↔ ∃ n, x ∈ F.space n := by
  refine ⟨h.exhaustive x,?_⟩
  rintro ⟨n,hx⟩
  have := h.finite n
  apply Submodule.finiteDimensional_of_le (S₂ := F.space n)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact h.stable n k _ hx

variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant] [SeparatingDual ℂ X] [SeparatingDual ℂ Y]

include h in
theorem Good.explicit_image
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (q : X →L[ℂ] Y) (hq : Function.Surjective q)
    (he : ∀ g x, q (t g x) = r g (q x)) :
    ∃ (B : Differential P r)
      (hb : ∀ a x, q.toLinearMap (F.act a x) = B.act a (q.toLinearMap x)),
      Good P i r (F.image q.toLinearMap B.act hb) := by
  have ho (y) : r 1 y = y := by
    obtain ⟨x,rfl⟩ := hq y
    rw [← he,h.one]
  have hm (g l y) : r (g*l) y = r g (r l y) := by
    obtain ⟨x,rfl⟩ := hq y
    rw [← he,h.mul,he,he]
  let u : D →* (Y →L[ℂ] Y) :=
    ⟨⟨r,ContinuousLinearMap.ext ho⟩,fun g l ↦ ContinuousLinearMap.ext (hm g l)⟩
  obtain ⟨A,hA⟩ := h.differential
  obtain ⟨B⟩ := A.exists_quotient q he hq
  have hb (a x) : q.toLinearMap (F.act a x) = B.act a (q.toLinearMap x) := by
    rw [← hA]
    exact A.intertwines_act q he B a x
  have := h.good
  refine ⟨B,hb,
    ⟨ho,hm,⟨B,rfl⟩,?_,?_,?_,F.image_finite _ _ hb⟩⟩
  · rintro n k _ ⟨x,hx,rfl⟩
    exact ⟨_,h.stable n k x hx,he _ _⟩
  · intro n
    have := h.finite n
    change FiniteDimensional ℂ ((F.space n).map q.toLinearMap)
    infer_instance
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := finite_lift (t := h.hom) (r := u) hs ha hq he hy
    obtain ⟨n,hn⟩ := h.exhaustive x hx
    exact ⟨n,x,hn,rfl⟩

include h in
theorem Good.image
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (q : X →L[ℂ] Y) (hq : Function.Surjective q)
    (he : ∀ g x, q (t g x) = r g (q x)) :
    ∃ G : Layers V Y, Good P i r G ∧ ∃ p : F.Gr →ₗ[Poly V] G.Gr, Function.Surjective p := by
  obtain ⟨B,hb,hg⟩ := h.explicit_image hs ha q hq he
  exact ⟨_,hg,_,F.onto_image _ _ hb⟩

end Layers

end BMSZ.Analysis.SectionTen.Moment
