import CombUnipotent.Analysis.IntegralCompareClosed
import CombUnipotent.Analysis.IntegralThetaEquivariant

/-! # Ambient hypotheses for passing from compact finite vectors to closed subquotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

open MeasureTheory QuotientDual StarExact
variable {X Y H K : Type*} [Group H] [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [AddCommGroup Y] [Module ℂ Y]
  [TopologicalSpace Y] {i : K →* H} {t : H →* (X →L[ℂ] X)} {r : H →* (Y →L[ℂ] Y)}
  {dk : Measure K}

/-- Topological domain on which we compute associated cycles by good filtrations. -/
structure Admits (dk : Measure K) (i : K →* H) (t : H →* (X →L[ℂ] X)) : Prop where
  group : IsTopologicalAddGroup X
  poly : PolynormableSpace ℂ X
  separated : T2Space X
  strong : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x
  average : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ}

theorem image_topology [IsTopologicalAddGroup X] (q : X →L[ℂ] Y) (ho : IsOpenMap q)
    (hq : Function.Surjective q) : IsTopologicalAddGroup Y := by
  have : ContinuousAdd Y := by
    constructor
    have hs : Function.Surjective (Prod.map q q) := by
      rintro ⟨a,b⟩
      obtain ⟨x,rfl⟩ := hq a
      obtain ⟨y,rfl⟩ := hq b
      exact ⟨(x,y),rfl⟩
    apply ((ho.prodMap ho).isQuotientMap (q.continuous.prodMap q.continuous) hs).continuous_iff.mpr
    simpa only [Function.comp_def,Prod.map_fst,Prod.map_snd,map_add] using
      q.continuous.comp (continuous_add (M := X))
  have : ContinuousNeg Y := by
    constructor
    apply (ho.isQuotientMap q.continuous hq).continuous_iff.mpr
    simpa only [Function.comp_def,map_neg] using q.continuous.comp (continuous_neg (G := X))
  exact IsTopologicalAddGroup.mk

theorem Admits.image [T2Space Y] (h : Admits dk i t)
    (q : X →L[ℂ] Y) (ho : IsOpenMap q) (hq : Function.Surjective q)
    (he : ∀ g x, q (t g x) = r g (q x)) :
    Admits dk i r := by
  have := h.group
  have := h.poly
  have := image_topology q ho hq
  refine ⟨this,polynormable_image q ho hq,inferInstance,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hq y
    simpa only [Function.comp_def,he] using q.continuous.comp (h.strong x)
  · intro κ hκ y
    obtain ⟨x,rfl⟩ := hq y
    obtain ⟨w,hw⟩ := h.average κ hκ x
    exact ⟨q w,fun L ↦ by simpa only [ContinuousLinearMap.comp_apply,he] using hw (L.comp q)⟩

end BMSZ.Analysis.SectionTen.Moment.Layers
