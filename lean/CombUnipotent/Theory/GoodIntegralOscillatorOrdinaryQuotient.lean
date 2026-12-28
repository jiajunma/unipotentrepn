import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryPair
import CombUnipotent.Analysis.IntegralTenJoint
import CombUnipotent.Theory.InducedUnitaryHilbert

/-! # Strong Howe duality gives uniqueness on actual simple quotients -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.StarExact Analysis.QuotientDual
open GoodCoinvariant
open scoped Classical

namespace OscillatorChoice.Rallis.OrdinaryPair

variable {P : GoodCoinvariant.Pair} {X : Theory.Action P.source.G}
  {Y V Z : Theory.Action P.target.G} (q : P.Projection X Y)
  (h : P.Howe) (hx : X ∈ P.source.cw) (sx : X.Simple)

include q h hx sx in
/-- Both quotient maps have the same kernel even when their codomains
are only isomorphic. -/
theorem kernel_le (hv : V ∈ P.target.cw) (sv : V.Simple)
    (hz : Z ∈ P.target.cw) (sz : Z.Simple)
    (f : Y.V →L[ℂ] V.V) (g : Y.V →L[ℂ] Z.V)
    (hf : Y.Intertwines V f) (hg : Y.Intertwines Z g)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (of' : IsOpenMap f) (og : IsOpenMap g) {y : Y.V} (hy : f y = 0) : g y = 0 := by
  obtain ⟨e,he⟩ := h.target (q.related hx sx hv sv ⟨f,hf,sf,of'⟩)
    (q.related hx sx hz sz ⟨g,hg,sg,og⟩)
  let F := e.toContinuousLinearMap.comp f
  have hF : Y.Intertwines Z F := by
    intro a v
    change e (f (Y.act a v)) = Z.act a (e (f v))
    rw [hf,he]
  have := sz.1
  obtain ⟨z,hz₀⟩ := exists_ne (0 : Z.V)
  obtain ⟨v,rfl⟩ := (e.surjective.comp sf) z
  obtain ⟨c,hc⟩ := q.multiplicity h hx sx hz sz F g hF hg ⟨v,hz₀⟩
  rw [hc]
  change c • e (f y) = 0
  rw [hy,map_zero,smul_zero]

variable {G : Type} [Group G] (A : Theory.Action G)
open InducedUnitary (operators)

abbrev invariant := Invariant (operators A)

variable (U : invariant A)

def head : Theory.Action G where
  V := Layer (whole (operators A)) U
  hausdorff := by
    have := over_closed (whole (operators A)) U
    infer_instance
  act := {
    toFun := fun g ↦ (onLayer (whole (operators A)) U g).toLinearMap
    map_one' := LinearMap.ext fun x ↦ by rw [map_one]; rfl
    map_mul' := fun g k ↦ LinearMap.ext fun x ↦ by rw [map_mul]; rfl }
  cont g := (onLayer (whole (operators A)) U g).continuous

def quotientMap : A.V →L[ℂ] (head A U).V :=
  (over (whole (operators A)) U).mkQL.comp (asWhole (operators A)).toContinuousLinearMap

theorem equivariant : A.Intertwines (head A U) (quotientMap A U) := fun _ _ ↦ rfl

theorem onto : Function.Surjective (quotientMap A U) :=
  (over (whole (operators A)) U).mkQ_surjective.comp (asWhole (operators A)).surjective

theorem openMap : IsOpenMap (quotientMap A U) :=
  (over (whole (operators A)) U).isOpenMap_mkQ.comp
    (asWhole (operators A)).toHomeomorph.isOpenMap

theorem vanishes (x : A.V) : quotientMap A U x = 0 ↔ x ∈ U.val :=
  Submodule.Quotient.mk_eq_zero _

theorem simple_head (hu : MaximalIn (whole (operators A)) U) : (head A U).Simple :=
  ⟨layer_nonzero _ _ hu.1,InductionStep.simple _ _ hu⟩

end OscillatorChoice.Rallis.OrdinaryPair

end BMSZ.Theory.GoodIntegral
