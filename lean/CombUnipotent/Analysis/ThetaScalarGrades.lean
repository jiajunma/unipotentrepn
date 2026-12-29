import CombUnipotent.Analysis.ThetaScalarSymbols

/-!
# Passing from fixed polynomials to a closed span in the oscillator

Each grade is finite dimensional. Its character vectors are enough
to test membership in the closed space of the span argument.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open Moment.Fock MeasureTheory MvPolynomial

variable {ι J : Type*} {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulRightInvariant] [NeZero dk]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {r : K →* (E →L[ℂ] E)} {χ : K →* ℂ} {φ : Pol ι →ₗ[ℂ] E} {q : J → Pol ι}

include dk in
theorem grades [Finite ι] (hc : Continuous χ) (hr : ∀ x, Continuous fun k ↦ r k x)
    (hd : DenseRange φ)
    (ha : ∀ k d (p : Slot ι d), ∃ z ∈ Slot ι d, φ z = r k (φ p.val))
    (hq : ∀ j, IsHomogeneous (q j) 2)
    (hf : ∀ d (p : Slot ι d), (∀ k, r k (φ p.val) = χ k • φ p.val) →
      p.val = 0 ∨ ∃ n : ℕ, d = 2*n ∧ p.val ∈ (symbols q)^n)
    {U : Submodule ℂ E} (hu : IsClosed (U : Set E)) (hv : φ 1 ∈ U)
    (hχ : ∀ k x, r k x - χ k • x ∈ U) (hs : Step q φ U) : U = ⊤ := by
  have h (d) (ih : ∀ n, d = 2*n → (symbols q)^n ≤ U.comap φ) (p : Slot ι d) :
      φ p.val ∈ U := by
    let D := (Slot ι d).map φ
    have : FiniteDimensional ℂ D :=
      Module.Finite.of_fg ((homogeneousSubmodule_fg ι ℂ d).map φ)
    refine reduce_grade dk hc hr D.isClosed_of_finiteDimensional hu ?_ hχ ?_
      (show φ p.val ∈ D from ⟨_,p.prop,rfl⟩)
    · rintro k _ ⟨z,hz,rfl⟩
      exact ha k d ⟨z,hz⟩
    rintro _ ⟨z,hz,rfl⟩ he
    rcases hf d ⟨z,hz⟩ he with h | ⟨n,e,h⟩
    · change z = 0 at h
      rw [h,map_zero]
      exact U.zero_mem
    exact ih n e h
  refine top_unique fun x _ ↦ closure_minimal ?_ hu (hd x)
  rintro _ ⟨p,rfl⟩
  exact all_degrees q hq hs hv h p

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
