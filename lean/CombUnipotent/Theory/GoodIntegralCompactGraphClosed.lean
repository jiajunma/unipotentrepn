import CombUnipotent.Theory.GoodIntegralCompactGraph

/-! # The invariant derivative graph is closed -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

namespace CompactJet

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {D : Set (ℝ → K)} {P : Subgroup K} {χ : P →* ℂ}
  [CompactSpace K]

omit [CompactSpace K] in
/-- The scalar derivative condition is equivalent to continuous integral
identities, at all base points of a one-parameter subgroup. -/
theorem line_identity (f g : C(K,ℂ)) {d : ℝ → K} (hd : Direction d) :
    (∀ a : K, HasDerivAt (fun t ↦ f (a*d t)) (g a) 0) ↔
    ∀ a : K, ∀ t : ℝ, f (a*d t) - f a = ∫ s in (0:ℝ)..t, g (a*d s) := by
  have hc (a : K) : Continuous (fun s ↦ g (a*d s)) :=
    g.continuous.comp (continuous_const.mul hd.cont)
  constructor
  · intro h a t
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := t)
      (fun s _ ↦ Extension.Direction.full hd h a s) ((hc a).intervalIntegrable _ _)
    simpa only [hd.zero,mul_one] using he.symm
  · intro h a
    have e : (fun t ↦ f (a*d t)) = fun t ↦ (∫ s in (0:ℝ)..t, g (a*d s)) + f a :=
      funext fun t ↦ (sub_eq_iff_eq_add.mp (h a t))
    have ht := intervalIntegral.integral_hasDerivAt_right ((hc a).intervalIntegrable (0:ℝ) 0)
      (hc a).aestronglyMeasurable.stronglyMeasurableAtFilter (hc a).continuousAt
    rw [e]
    simpa only [hd.zero,mul_one] using ht.add_const (f a)

private theorem closed_all {ι X : Type} [TopologicalSpace X] {r : X → ι → Prop}
    (h : ∀ i, IsClosed {x | r x i}) : IsClosed {x | ∀ i, r x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem graph_closed (hD : ∀ d ∈ D, Direction d) :
    IsClosed (graph D P χ : Set (List ↥D → C(K,ℂ))) := by
  change IsClosed {z : List ↥D → C(K,ℂ) |
    (∀ p : P, ∀ a : K, z [] (p.val*a) = χ p * z [] a) ∧
    ∀ w (d : D) (a : K), HasDerivAt (fun t ↦ z w (a*d.val t)) (z (d::w) a) 0}
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ ?_
  · exact closed_all fun p ↦ closed_all fun a ↦
      isClosed_eq (by fun_prop) (by fun_prop)
  · refine closed_all fun w ↦ closed_all fun d ↦ ?_
    simp_rw [line_identity _ _ (hD _ d.prop)]
    refine closed_all fun a ↦ closed_all fun t ↦ ?_
    have hd := (hD _ d.prop).cont
    exact isClosed_eq (by fun_prop) (by fun_prop)

end CompactJet

end Directional

end BMSZ.Theory.GoodIntegral
