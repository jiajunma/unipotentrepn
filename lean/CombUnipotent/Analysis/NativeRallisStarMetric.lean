import CombUnipotent.Analysis.NativeRallisStarHermitian

/-! # Finite sums and unitary twists of scalar Haar forms -/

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

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type}
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]
    {σ : G →* (X →L[ℂ] X)} {H : Positive.Form X}

theorem unitary_twist (h : UnitaryForm (fun g ↦ σ g) H) (χ : UnitaryCharacter G) :
    UnitaryForm (fun g ↦ χ.twist σ g) H := by
  refine ⟨h.continuous,h.hermitian,h.positive,fun g v w ↦ ?_⟩
  change H (χ.val g • σ g v) (χ.val g • σ g w) = _
  rw [map_smulₛₗ H,LinearMap.smul_apply,map_smul,smul_smul]
  have hu : conj (χ.val g) * χ.val g = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,χ.unit,one_pow,Complex.ofReal_one]
  rw [hu,one_smul,h.invariant]

section
variable {I : Type} [Fintype I] {E : I → Type}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, TopologicalSpace (E i)]
  (B : ∀ i, Positive.Form (E i))

def sumForm : Positive.Form (∀ i, E i) :=
  ∑ i, ((B i).comp (LinearMap.proj i)).compl₂ (LinearMap.proj i)

omit [∀ i, TopologicalSpace (E i)] in
theorem sumForm_apply (x y : ∀ i, E i) :
    sumForm B x y = ∑ i, B i (x i) (y i) := by
  simp only [sumForm,LinearMap.sum_apply]
  rfl

omit [Group G] [TopologicalSpace G] in
theorem unitary_sum (a : ∀ i, G → E i →L[ℂ] E i)
    (h : ∀ i, UnitaryForm (fun g ↦ a i g) (B i)) :
    UnitaryForm (fun g ↦ piAct a g) (sumForm B) := by
  constructor
  · simp only [sumForm_apply]
    exact continuous_finsetSum _ fun i _ ↦ (h i).continuous.comp
      (((continuous_apply i).comp continuous_fst).prodMk
        ((continuous_apply i).comp continuous_snd))
  · intro x y
    rw [sumForm_apply,sumForm_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (h i).hermitian _ _
  · intro x hx
    rw [sumForm_apply,Complex.re_sum]
    have hn : ∃ i, x i ≠ 0 := by
      by_contra! hn
      exact hx (funext hn)
    obtain ⟨j,hj⟩ := hn
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j,Finset.mem_univ _,(h j).positive _ hj⟩
    by_cases e : x i = 0
    · simp [e]
    exact ((h i).positive _ e).le
  · intro g x y
    rw [sumForm_apply,sumForm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (h i).invariant g (x i) (y i)
end

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
