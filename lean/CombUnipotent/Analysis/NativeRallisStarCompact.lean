import CombUnipotent.Analysis.NativeRallisStarFinite
import CombUnipotent.Analysis.NativeRallisStarProjection

/-! # Lemma 7.9(d) on compact-finite vectors, including the zero-dimensional row -/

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

open QuotientDual
variable (P : SiegelProblem) (hc : P.s = .Cstar)
  (u : ∀ i, Copy P.factors i)

/-- Exactness on compact-finite vectors and in the sense of dense images. -/
structure CompactExact
    (p : (SiegelResidual.factor P.factors).X →L[ℂ] (∀ j, (LowerFamily.Z P hc).space j)) :
    Prop where
  injective : Function.Injective (SiegelResidual.upper P.factors u)
  upper_intertwines : ∀ g x, SiegelResidual.upper P.factors u (piAct P.family.action g x) =
    (SiegelResidual.factor P.factors).τ g (SiegelResidual.upper P.factors u x)
  lower_intertwines : ∀ g x, p ((SiegelResidual.factor P.factors).τ g x) =
    (LowerFamily.Z P hc).action g (p x)
  dense : DenseRange p
  kernel : p.ker = (SiegelResidual.upper P.factors u).range.topologicalClosure
  middle : ∀ x, FiniteOrbit P.R.native.K.subtype (SiegelResidual.factor P.factors).τ x →
    (p x = 0 ↔ ∃! y, FiniteOrbit P.R.native.K.subtype (CW.upperAction P.family) y ∧
      SiegelResidual.upper P.factors u y = x)
  onto : ∀ y, FiniteOrbit P.R.native.K.subtype (CW.lowerAction (LowerFamily.Z P hc)) y →
    ∃ x, FiniteOrbit P.R.native.K.subtype (SiegelResidual.factor P.factors).τ x ∧ p x = y

set_option maxHeartbeats 1250000 in
theorem lemma_7_9_d_compact : ∃ p, CompactExact P hc u p := by
  let Z := LowerFamily.Z P hc
  let f := SiegelResidual.upper P.factors u
  have h := smaller P hc
  have hm := LowerFamily.matched P hc
  have hi : Function.Injective f :=
    (SiegelResidual.first_injective P.factors hc).comp (Exact.joint_injective P u)
  have hf := SiegelResidual.upper_equivariant P.factors u
  obtain ⟨_,⟨B⟩⟩ := Directional.reciprocal_exists (SiegelResidual.chart P.factors)
    (P.factors.natural _).continuous
  let v := fun j ↦ Classical.choice
    (SiegelResidual.image P.factors Z B j (SiegelBoundary.lower P hc Z))
  let c := fun j ↦ LowerFamily.finite_dual P hc j h
  let l := fun j ↦ Classical.choice (lower_projection P hc j B (v (SiegelResidual.reverse j)))
  let p := SiegelResidual.quotient P.factors Z B c v l
  have he := SiegelResidual.equivariant P.factors Z B c v l
  have hd := lower_dense P Z B v c l hc hm (LowerFamily.simple_of_tests P hc h)
  have hk : p.ker = f.range.topologicalClosure := by
    unfold p
    rw [Exact.kernel P Z B v c l,Exact.ann_exact P Z B v hc hm u]
  refine ⟨p,hi,hf,he,hd,hk,?_,fun y hy ↦ finite_lift_dense (CW.factor_module P.factors)
    (CW.lower_module Z) (LowerFamily.sum_rank P hc h) p he y (hd y) hy⟩
  intro x hx
  change x ∈ p.ker ↔ _
  rw [hk]
  constructor
  · intro hx'
    obtain ⟨y,hy,hey⟩ := finite_lift_dense (CW.upper_module P.family)
      (CW.factor_module P.factors) (CW.scalar_rank (SiegelResidual.chart P.factors)
        (CW.factor_module P.factors)) f hf x hx' hx
    exact ⟨y,⟨hy,hey⟩,fun _ h' ↦ hi (h'.2.trans hey.symm)⟩
  · rintro ⟨y,⟨_,hy⟩,_⟩
    exact Submodule.le_topologicalClosure _ ⟨y,hy⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
