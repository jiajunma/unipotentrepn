import CombUnipotent.Analysis.NativeRallisStarLower
import CombUnipotent.Analysis.NativeRallisStarUpper
import CombUnipotent.Analysis.NativeRallisStarEndpoint

/-! # Closed scalar images suffice for the strict sequence in Lemma 7.9(d) -/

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

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace ScalarAdjoint
variable {R : ClassicalGroup}

section
variable {V W X : Type}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (f : V →L[ℂ] W) (p : X →L[ℂ] V) (hp : DenseRange p)
    (h : IsClosed (Set.range (f.comp p)))

include hp h

theorem image_eq : Set.range f = Set.range (f.comp p) := by
  have hm : Set.MapsTo f (Set.range p) (Set.range (f.comp p)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨y,rfl⟩
    exact h.closure_subset (hm.closure f.continuous (hp y))
  · rintro _ ⟨x,rfl⟩
    exact ⟨p x,rfl⟩

theorem onto_of_image (hi : Function.Injective f) : Function.Surjective p := by
  intro y
  obtain ⟨x,hx⟩ := (show f y ∈ Set.range (f.comp p) by
    rw [← image_eq f p hp h]; exact Set.mem_range_self _)
  exact ⟨x,hi hx⟩
end

variable (P : SiegelProblem) (hc : P.s = .Cstar) {Z : Sections P.R} (B : Dual P.factors Z)

include B in
theorem lower_injection :
    ∃ l : (∀ j, (LowerFamily.Z P hc).space j) →L[ℂ] Z.X,
      Function.Injective l ∧ ∀ g x, l ((LowerFamily.Z P hc).action g x) = Z.τ g (l x) := by
  let W := LowerFamily.Z P hc
  let v := fun j ↦ Classical.choice
    (SiegelResidual.image P.factors W B j (SiegelBoundary.lower P hc W))
  let c := fun j ↦ LowerFamily.finite_dual P hc j (smaller P hc)
  let p := fun j ↦ Classical.choice (lower_projection P hc j B (v (SiegelResidual.reverse j)))
  have hd := lower_dense P W B v c p hc (LowerFamily.matched P hc)
    (LowerFamily.simple_of_tests P hc (smaller P hc))
  exact ⟨lowerMap P W B v,lowerMap_injective P W B v c p hd,lowerMap_equivariant P W B v⟩

include B in
set_option maxHeartbeats 650000 in
theorem two_operators (u : ∀ i, Copy P.factors i) :
    let Y := SiegelResidual.factor P.factors
    let f := SiegelResidual.upper P.factors u
    ∃ (a : Z.X →L[ℂ] Y.X) (b : Y.X →L[ℂ] Z.X),
      (∀ g x, a (Z.τ g x) = Y.τ g (a x)) ∧
      (∀ g y, b (Y.τ g y) = Z.τ g (b y)) ∧
      Set.range a ⊆ Set.range f ∧ b.ker = f.range.topologicalClosure ∧
      (IsClosed (Set.range a) → (P.xs.sum = 2 ∨ IsClosed (Set.range b)) →
        P.Rallis ∧ Strict P (LowerFamily.Z P hc)) := by
  intro Y f
  obtain ⟨_,q,_,hd,_,he⟩ := upper_transpose P hc u B
  obtain ⟨l,hl,hl'⟩ := lower_injection P hc B
  obtain ⟨p,hp⟩ := lemma_7_9_d_compact P hc u
  refine ⟨f.comp q,l.comp p,?_,?_,?_,?_,?_⟩
  · intro g x
    rw [ContinuousLinearMap.comp_apply,he]
    exact hp.upper_intertwines _ _
  · intro g y
    rw [ContinuousLinearMap.comp_apply,hp.lower_intertwines,hl']
    rfl
  · rintro _ ⟨x,rfl⟩
    exact ⟨q x,rfl⟩
  · rw [← hp.kernel]
    ext y
    change l (p y) = 0 ↔ p y = 0
    rw [← map_zero l,hl.eq_iff]
  · intro hq h
    apply hp.strict
    · rw [image_eq f q hd hq]; exact hq
    exact h.elim hp.lower_endpoint fun hb ↦ onto_of_image l p hp.dense hb hl

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
