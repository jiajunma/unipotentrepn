import CombUnipotent.Howe.CompactOrbit
import CombUnipotent.Analysis.ThetaAlgebraicAverage

/-!
# Polynomial evaluation on a finite compact orbit

The functional needed in a compact average need only agree
with polynomial evaluation on the orbit of the chosen vector.
Separation by the continuous dual gives such a functional.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual
open BMSZ.Analysis.SectionTen.Moment BMSZ.Howe
open Fock Fock.Schrodinger MvPolynomial Module
open scoped Classical ComplexConjugate
open Analysis.SectionTen.HarishChandra
namespace CompactOccurrence

variable {K ι E : Type} [TopologicalSpace K] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [SeparatingDual ℂ E]
  {φ : Pol ι →ₗ[ℂ] E}

def evaluate (z : ι → ℂ) : Module.Dual ℂ (Pol ι) where
  toFun p := eval z p
  map_add' p q := map_add _ p q
  map_smul' c p := by
    change eval z (c • p) = c * eval z p
    rw [← C_mul',map_mul,eval_C]

theorem orbit_functional (hφ : Function.Injective φ) {f : K → Pol ι}
    (hf : FiniteMap f) (z : ι → ℂ) :
    ∃ M : E →L[ℂ] ℂ, ∀ k, M (φ (f k)) = eval z (f k) := by
  obtain ⟨L,hL⟩ := extend_dual φ hφ (evaluate z)
  obtain ⟨I,_,v,c,_,he⟩ := hf
  let W := Submodule.span ℂ (Set.range fun i ↦ φ (v i))
  have hw (k) : φ (f k) ∈ W := by
    rw [he,map_sum]
    apply W.sum_mem
    intro i _
    rw [map_smul]
    exact W.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  obtain ⟨M,hM⟩ := continuous_test W L
  exact ⟨M,fun k ↦ (hM _ (hw k)).trans (hL _)⟩

end CompactOccurrence
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
