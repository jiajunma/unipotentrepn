import CombUnipotent.Analysis.IntegralFockWeyl
import CombUnipotent.Analysis.ThetaScalarMean

/-!
# Degree descent for the vacuum character

A vector in a positive even grade is reduced by one quadratic symbol.
The Weyl correction may mix degrees and is handled by strong induction.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open Moment.Fock MvPolynomial

variable {ι J : Type*} (q : J → Pol ι)

def symbols : Submodule ℂ (Pol ι) := Submodule.span ℂ (Set.range q)

theorem powers_degree (hq : ∀ j, IsHomogeneous (q j) 2) (n : ℕ) :
    (symbols q)^n ≤ Slot ι (2*n) := by
  have h : symbols q ≤ Slot ι 2 := Submodule.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact (mem_homogeneousSubmodule _ _).mpr (hq j))
  induction n with
  | zero =>
    rw [pow_zero,Nat.mul_zero,Submodule.one_le]
    exact (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_one _ _)
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact Submodule.mul_le.mpr fun _ ha _ hb ↦ (mem_homogeneousSubmodule _ _).mpr
      (((mem_homogeneousSubmodule _ _).mp (ih ha)).mul
        ((mem_homogeneousSubmodule _ _).mp (h hb)))

variable {X : Type*} [AddCommGroup X] [Module ℂ X] {φ : Pol ι →ₗ[ℂ] X}
  {U : Submodule ℂ X}

/-- Lower terms in the derivative are allowed in all grades up to the input grade. -/
def Step (q : J → Pol ι) (φ : Pol ι →ₗ[ℂ] X) (U : Submodule ℂ X) : Prop :=
  ∀ j d (p : Slot ι d), φ p.val ∈ U →
    ∃ t : Pol ι, t.totalDegree ≤ d ∧ φ (q j * p.val + t) ∈ U

theorem lower (hq : ∀ j, IsHomogeneous (q j) 2) (hs : Step q φ U) (n : ℕ)
    (ih : ∀ p : Pol ι, p.totalDegree ≤ 2*n → φ p ∈ U) :
    (symbols q)^(n+1) ≤ U.comap φ := by
  rw [pow_succ']
  apply Submodule.mul_le.mpr
  intro x hx y hy
  have h := powers_degree q hq n hy
  let p : Slot ι (2*n) := ⟨y,h⟩
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,rfl⟩ := h
    obtain ⟨t,ht,e⟩ := hs j _ p (ih _ (slot_degree p))
    rw [map_add] at e
    exact (U.add_mem_iff_left (ih t ht)).mp e
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- The compact reduction can be made independently in each homogeneous space. -/
theorem all_degrees (hq : ∀ j, IsHomogeneous (q j) 2) (hs : Step q φ U)
    (h1 : φ 1 ∈ U)
    (hr : ∀ d, (∀ n, d = 2*n → (symbols q)^n ≤ U.comap φ) →
      ∀ p : Slot ι d, φ p.val ∈ U) (p : Pol ι) : φ p ∈ U := by
  suffices h : ∀ d, ∀ p : Pol ι, p.totalDegree ≤ d → φ p ∈ U from h _ p le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hf
    rw [← decompose f,map_sum]
    apply U.sum_mem
    intro m hm
    refine hr m ?_ (part m f)
    rintro (_|n) e
    · rw [pow_zero,Submodule.one_le]
      exact h1
    exact lower q hq hs n (ih _ (by have := Finset.mem_range.mp hm; omega))

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
