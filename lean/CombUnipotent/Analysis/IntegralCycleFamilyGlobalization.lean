import CombUnipotent.Analysis.IntegralCycleFamilyCompletion
import CombUnipotent.Analysis.StarGenerationAlgebraic

/-! # The compact finite inverse of an injective map of globalizations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Globalization
open StarExact.Decay

variable {V K G X Y I : Type} [Group G] [Group K]
  [AddCommGroup V] [Module ℂ V] [Fintype I]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

/-- The existence part of Casselman-Wallach full faithfulness.
The analytic representations are fixed. The compact and infinitesimal
intertwining identities are on the compact finite submodules alone. -/
def Full (P : Paths V G I) (i : K →* G)
    (t : G →* (X →L[ℂ] X)) (r : G →* (Y →L[ℂ] Y)) : Prop :=
  ∀ (A : Moment.Differential P t) (B : Moment.Differential P r)
    (f : finiteSpace i t →ₗ[ℂ] finiteSpace i r),
    (∀ k x y, t (i k) x.val = y.val → r (i k) (f x).val = (f y).val) →
    (∀ a x y, A.act a x.val = y.val → B.act a (f x).val = (f y).val) →
    ∃ F : X →L[ℂ] Y, ∀ x : finiteSpace i t, F x.val = (f x).val

variable {P : Paths V G I} {i : K →* G}
  {t : G →* (X →L[ℂ] X)} {r : G →* (Y →L[ℂ] Y)} {p : X →L[ℂ] Y}

/-- An injective intertwiner covering all compact finite vectors induces
an algebraic isomorphism on them. -/
theorem finite_equiv (hp : Function.Injective p)
    (he : ∀ g x, p (t g x) = r g (p x))
    (hfin : ∀ y, FiniteOrbit i r y → y ∈ Set.range p) :
    ∃ e : finiteSpace i t ≃ₗ[ℂ] finiteSpace i r, ∀ y, p (e.symm y).val = y.val := by
  let u : finiteSpace i t →ₗ[ℂ] finiteSpace i r :=
    (p.toLinearMap.comp (finiteSpace i t).subtype).codRestrict _
      (fun x ↦ FiniteOrbit.map p he x.prop)
  have hu : Function.Bijective u := by
    refine ⟨fun _ _ h ↦ Subtype.ext (hp (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hfin y hy
    exact ⟨⟨x,finiteOrbit_reflect hp he hy⟩,rfl⟩
  let e := LinearEquiv.ofBijective u hu
  exact ⟨e,fun y ↦ congrArg Subtype.val (e.apply_symm_apply y)⟩

theorem onto [SeparatingDual ℂ Y] [T2Space Y]
    (h : Full P i r t) (A : Moment.Differential P t) (B : Moment.Differential P r)
    (hp : Function.Injective p) (he : ∀ g x, p (t g x) = r g (p x))
    (hfin : ∀ y, FiniteOrbit i r y → y ∈ Set.range p)
    (hd : Dense (finiteSpace i r : Set Y)) : Function.Surjective p := by
  obtain ⟨e,hu⟩ := finite_equiv hp he hfin
  have hk (k : K) (x y : finiteSpace i r) (hy : r (i k) x.val = y.val) :
      t (i k) (e.symm x).val = (e.symm y).val := by
    apply hp
    rw [he,hu,hu,hy]
  have hl (a : Coordinate V) (x y : finiteSpace i r) (hy : B.act a x.val = y.val) :
      A.act a (e.symm x).val = (e.symm y).val := by
    apply hp
    rw [A.intertwines_act p he B,hu,hu,hy]
  obtain ⟨f,hf⟩ := h B A e.symm.toLinearMap hk hl
  have hpf : p ∘ f = id := by
    have h₀ : (finiteSpace i r : Set Y) ⊆ {y | p (f y) = y} :=
      fun y hy ↦ (congrArg p (hf ⟨y,hy⟩)).trans (hu ⟨y,hy⟩)
    exact funext fun y ↦ closure_minimal h₀
      (isClosed_eq (p.continuous.comp f.continuous) continuous_id) (hd y)
  exact fun y ↦ ⟨f y,congrFun hpf y⟩

end Globalization

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
