import CombUnipotent.Analysis.NativeWeylChains
import CombUnipotent.Analysis.IntegralFockCovariance
import CombUnipotent.Analysis.IntegralFockDualPair

/-! # Normal order for both actions on the same polynomial space -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open Module MvPolynomial BMSZ.ClassicalSpace

variable {ι : Type} [Fintype ι]

/-- The source principal symbol has the negative sign. Negating the entire
operator preserves its invariant subspaces and makes the symbol positive. -/
theorem Tail.reverse (E : Tail ι) :
    ∃ F : Tail ι, ∀ f p, F.op f p = -(E.op (-f) p) := by
  refine ⟨⟨-E.scalar, fun i j ↦ -E.mixed i j, fun i j ↦ -E.annihilation i j⟩, ?_⟩
  intro f p
  simp only [Tail.op_apply, Tail.apply, neg_smul, neg_mul, neg_add, neg_neg,
    ← Finset.sum_neg_distrib]

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (C : Chart P Q α β) (R : Oscillator P Q β)
  (ho : LinearMap.range β = P.polarization Q)

namespace Chart

def onSource (u : Coordinate V) := R.derived C.dual 0 (traceDirection Q u).val

def onTarget (u : Coordinate W) := R.derived C.dual (traceDirection P u).val 0

include ho

theorem source_normal [Algebra (Poly V) (Pol ι)]
    (hα : algebraMap (Poly V) (Pol ι) = pullback α β) (N : Submodule ℂ (Pol ι))
    (hN : InvariantUnder (C.onSource R) N) (u : Coordinate V) :
    ∃ F : Tail ι, ∀ p ∈ N, F.op (creation u) p ∈ N := by
  obtain ⟨E, he⟩ := Oscillator.source C ho hα u
    (R.derived_covariance C.dual ho P.g.zero_mem (traceDirection Q u).prop.1)
  obtain ⟨F, hf⟩ := E.reverse
  refine ⟨F, fun p hp ↦ ?_⟩
  rw [hf, ← he]
  exact N.neg_mem (hN u p hp)

theorem target_normal [Algebra (Poly W) (Pol ι)]
    (hβ : algebraMap (Poly W) (Pol ι) = pullback β α) (N : Submodule ℂ (Pol ι))
    (hN : InvariantUnder (C.onTarget R) N) (u : Coordinate W) :
    ∃ F : Tail ι, ∀ p ∈ N, F.op (creation u) p ∈ N := by
  obtain ⟨F, hf⟩ := Oscillator.target C ho hβ u
    (R.derived_covariance C.dual ho (traceDirection P u).prop.1 Q.g.zero_mem)
  refine ⟨F, fun p hp ↦ ?_⟩
  rw [← hf]
  exact hN u p hp

end Chart
end BMSZ.Analysis.SectionTen.Moment.Fock
