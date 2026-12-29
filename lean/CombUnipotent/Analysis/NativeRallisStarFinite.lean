import CombUnipotent.Analysis.NativeRallisStarDense

/-! # Compact-finite lifting through a dense intertwiner -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large


open QuotientDual StarExact

theorem finite_lift_dense {R : ClassicalGroup} {X Y : Type}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {t : R.G →* (X →L[ℂ] X)} {r : R.G →* (Y →L[ℂ] Y)}
    (a : CW.ModuleOf R t) (b : CW.ModuleOf R r) (ha : CW.Rank R r)
    (p : X →L[ℂ] Y) (he : ∀ g x, p (t g x) = r g (p x))
    (y : Y) (hc : y ∈ closure (Set.range p)) (hy : FiniteOrbit R.native.K.subtype r y) :
    ∃ x, FiniteOrbit R.native.K.subtype t x ∧ p x = y := by
  have := a.frechet.t2
  have := a.frechet.poly
  have := b.frechet.t2
  have := b.frechet.poly
  have := Moment.separating (X := X)
  have := Moment.separating (X := Y)
  obtain ⟨x,rfl⟩ := CW.finite_lift a b ha p he y hc hy
  obtain ⟨κ,hκ,hf,h⟩ := reproduced_inverse
    (finite_reproduced R.dk R.native.K.subtype r (p x) (b.compact _) hy)
  obtain ⟨v,hv,hv'⟩ := Moment.orbit_of_average a.inverse a.accepts hκ hf x
  refine ⟨v,hv,(SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun L ↦ ?_⟩
  exact (hv' (L.comp p)).trans (by
    simp only [ContinuousLinearMap.comp_apply,he]
    exact (h L).symm)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
