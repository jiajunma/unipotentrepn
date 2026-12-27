import CombUnipotent.Analysis.IntegralTenLayer

/-! # Howe multiplicity one on the joint representation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {H : Type*} {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {L : G → E →L[ℂ] E} {N : H → E →L[ℂ] E}

/-- Nonzero maps out of the joint representation, invariant on the source side. -/
structure Joint (L : G → E →L[ℂ] E) (N : H → E →L[ℂ] E)
    (t : G →* (X →L[ℂ] X)) (f : E →L[ℂ] X) : Prop where
  separated : T2Space X
  onto : Function.Surjective f
  openMap : IsOpenMap f
  nonzero : f ≠ 0
  equivariant : ∀ g x, f (L g x) = t g (f x)
  invariant : ∀ h x, f (N h x) = f x

/-- The two parts of the Howe duality input, uniqueness up to equivalence
and multiplicity one for a fixed irreducible target. -/
structure Duality (L : G → E →L[ℂ] E) (N : H → E →L[ℂ] E) : Prop where
  unique : ∀ {X Y : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {t : G →* (X →L[ℂ] X)} {r : G →* (Y →L[ℂ] Y)}
    {f : E →L[ℂ] X} {p : E →L[ℂ] Y},
    Positive.Irreducible (fun g ↦ (t g).toLinearMap) →
    Positive.Irreducible (fun g ↦ (r g).toLinearMap) →
    Joint L N t f → Joint L N r p →
      ∃ e : X ≃L[ℂ] Y, ∀ g x, e (t g x) = r g (e x)
  one : ∀ {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {t : G →* (X →L[ℂ] X)} {f p : E →L[ℂ] X},
    Positive.Irreducible (fun g ↦ (t g).toLinearMap) →
    Joint L N t f → Joint L N t p → ∃ c : ℂ, ∀ x, p x = c • f x

variable {Y : Type u} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {r : G →* (Y →L[ℂ] Y)} {f : E →L[ℂ] X} {p : E →L[ℂ] Y}

theorem Duality.kernel_le (h : Duality L N)
    (ht : Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (hr : Positive.Irreducible (fun g ↦ (r g).toLinearMap))
    (hf : Joint L N t f) (hp : Joint L N r p) {x} (hx : f x = 0) : p x = 0 := by
  obtain ⟨e,he⟩ := h.unique ht hr hf hp
  have ha : Joint L N r (e.toContinuousLinearMap.comp f) := by
    refine ⟨hp.separated,e.surjective.comp hf.onto,
      e.toHomeomorph.isOpenMap.comp hf.openMap,fun h ↦ hf.nonzero ?_,fun g y ↦ ?_,fun g y ↦ ?_⟩
    · ext z
      apply e.injective
      change e (f z) = e 0
      rw [map_zero]
      exact DFunLike.congr_fun h z
    · change e (f (L g y)) = r g (e (f y))
      rw [hf.equivariant,he]
    · simp only [ContinuousLinearMap.comp_apply,hf.invariant]
  obtain ⟨c,hc⟩ := h.one hr ha hp
  rw [hc,ContinuousLinearMap.comp_apply,hx,map_zero,smul_zero]

end InductionStep

end BMSZ.Analysis.SectionTen
